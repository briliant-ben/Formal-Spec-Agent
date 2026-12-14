"""Native composition of a frozen base task with reviewed protocol propositions.

Lean modules are trusted source supplied by the workspace owner, not sandboxed
worker data. The caller pins the manifest separately from the proof directory.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from . import lean_backend as gate

HERE = Path(__file__).resolve().parent
SCHEMA = 'fsa-lean-protocol-v1'
NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]*')
MODULES = ('ProtocolClaims', 'ProtocolProofs')
STATUS = 'checked_protocol_contract'


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(items):
    result = {}
    for key, value in items:
        require(key not in result, 'Duplicate JSON key')
        result[key] = value
    return result


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=unique)


def sources(root, manifest, pin):
    root, manifest = root.resolve(), manifest.resolve()
    require(manifest.is_relative_to(root) and gate.sha(manifest) == pin, 'Manifest digest differs')
    m = read(manifest)
    require(set(m) == {'schema', 'files', 'theorems'} and m['schema'] == SCHEMA, 'Bad protocol manifest')
    require(set(m['files']) == {'base', 'proofs', *MODULES}, 'Missing or extra source')
    paths = {}
    for key, item in m['files'].items():
        require(set(item) == {'path','sha256'}, 'Bad source record')
        path = gate.inside(root, item['path'])
        require(gate.sha(path) == item['sha256'], 'Changed input: '+key)
        paths[key] = path
    names = m['theorems']
    require(isinstance(names,list) and 0 < len(names) <= 512 and
            all(isinstance(n,str) and NAME.fullmatch(n) for n in names) and
            len(set(names)) == len(names), 'Expected unique theorem names')
    require(read(paths['base'])['schema']=='fsa-lean-typed-efsm-task-v1',
            'This version accepts timer-free typed EFSM tasks')
    return paths, m


def audit_source(names):
    lines = ['import ProtocolProofs', 'namespace ProtocolAudit']
    for n in names:
        lines.extend([f'theorem {n} : ProtocolClaims.{n} := ProtocolProofs.{n}',
                      f'#print axioms ProtocolAudit.{n}'])
    return '\n'.join(lines)+'\nend ProtocolAudit\n'


def hashes(root):
    entries = list(root.rglob('*'))
    require(not any(p.is_symlink() for p in entries), 'Symlink in evidence')
    return {str(p.relative_to(root)):gate.sha(p) for p in entries
            if p.is_file() and p != root/'result.json'}


def check(manifest, root, pin, out, lean, bundle=None):
    root, out = root.resolve(), out.resolve()
    paths, m = sources(root,manifest,pin)
    base_pin = m['files']['base']['sha256']
    names = m['theorems']
    require(not out.exists() and not out.is_relative_to(root) and
            not out.is_relative_to(HERE.parent), 'Need fresh external output')
    tools = [Path(__file__),HERE/'lean_backend.py',HERE/'lean'/'BitFields.lean']
    identity = {p.name:gate.sha(p) for p in tools}
    if bundle is not None:
        bundle = bundle.resolve()
        require(not out.is_relative_to(bundle), 'Output inside certificate')
        old = read(bundle/'result.json')
        require(old['status']==STATUS and old['manifest']==pin and old['tools']==identity
                and old['outputs']==hashes(bundle), 'Invalid retained protocol certificate')
        require(gate.sha(bundle/'base'/'proofs.json')==m['files']['proofs']['sha256'],
                'Base proofs differ')
    out.mkdir(parents=True)
    base = out/'base'
    if bundle is None:
        result = gate.check(paths['base'],root,base,paths['proofs'],base_pin,lean)
    else:
        result = gate.verify(bundle/'base',paths['base'],root,base,base_pin,lean)
    require(result['status']=='checked_typed_efsm_contract','Base verification failed')
    tool = str(Path(shutil.which(str(lean)) or lean).resolve())
    require(gate.sha(Path(tool))==result['lean_binary_sha256'],'Lean binary differs')
    target = out/'protocol'
    target.mkdir()
    for name in MODULES:
        shutil.copyfile(paths[name],target/(name+'.lean'))
        require(gate.sha(target/(name+'.lean'))==m['files'][name]['sha256'],'Source changed')
    shutil.copyfile(tools[-1],target/'BitFields.lean')
    require(gate.sha(target/'BitFields.lean')==identity['BitFields.lean'],'BitFields changed')
    (target/'ProtocolAudit.lean').write_text(audit_source(names))
    env = dict(PATH=os.defpath,LANG='C.UTF-8',LEAN_PATH=os.pathsep.join(map(str,[target,base])))
    for mod in ['BitFields',*MODULES,'ProtocolAudit']:
        run = subprocess.run([tool,'-o',mod+'.olean',mod+'.lean'],cwd=target,env=env,
                             capture_output=True,text=True,timeout=90)
        (target/(mod+'.log')).write_text(run.stdout+run.stderr)
        require(run.returncode==0, 'Lean failed: '+mod)
    bit_axioms = {n:gate.read_axioms((target/'BitFields.log').read_text(),
                                    'FormalSpecAgent.BitFields.'+n)
                  for n in ('byte_laws','byte_halves')}
    axioms = {n:gate.read_axioms(run.stdout,'ProtocolAudit.'+n) for n in names}
    require(sources(root,manifest,pin)==(paths,m) and
            all(gate.sha(p)==identity[p.name] for p in tools),'Inputs changed')
    gate.inspect_certificate(base,paths['base'],root,base_pin)
    summary = dict(schema=SCHEMA,status=STATUS,manifest=pin,tools=identity,
                   generic_goals=len(result['goals']),protocol_axioms=axioms,bit_axioms=bit_axioms,
                   lean=result['lean_version'],outputs=hashes(out))
    if bundle is not None:
        require(set(summary)==set(old) and all(summary[k]==old[k] for k in summary if k!='outputs'),
                'Retained result differs from fresh proof')
        for source in target.glob('*.lean'):
            require(gate.sha(source)==gate.sha(bundle/'protocol'/source.name),'Retained source differs')
        audit = (bundle/'protocol'/'ProtocolAudit.log').read_text()
        require(all(gate.read_axioms(audit,'ProtocolAudit.'+n)==axioms[n] for n in names),
                'Retained axiom audit differs')
    gate.write(out/'result.json',summary)
    return summary


def main(argv, verify=False):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--protocol',action='store_true',required=True)
    if verify:
        p.add_argument('bundle',type=Path)
    p.add_argument('manifest',type=Path)
    p.add_argument('--workspace',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--manifest-sha256',required=True)
    p.add_argument('--lean',default='lean')
    a=p.parse_args(argv)
    try:
        r=check(a.manifest,a.workspace,a.manifest_sha256,a.out,a.lean,getattr(a,'bundle',None))
        print(json.dumps({k:v for k,v in r.items() if k!='outputs'}))
        return 0
    except (KeyError,TypeError,ValueError,OSError,subprocess.SubprocessError) as e:
        print(json.dumps(dict(status='rejected',reason=str(e))),file=sys.stderr)
        return 2
