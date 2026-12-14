"""Closed unsigned priority IR and artifact readers. No embedded protocol policy."""
import json
from pathlib import Path

def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError('duplicate field')
    return obj

def check(ok, what):
    if not ok:
        raise ValueError(what)

def load(path):
    data = json.loads(Path(path).read_text(), object_pairs_hook=unique)
    check(set(data) == {'schema','rows','default'} and
          data['schema'] == 'fsa-priority-u3-u8-u6-v1', 'schema')
    rows = data['rows']
    check(type(rows) is list and 0 < len(rows) <= 32, 'row count')
    def fits(x,n):
        return type(x) is int and 0 <= x < n
    for i,bit,y in rows:
        check(fits(i,8) and (bit is None or fits(bit,8)) and fits(y,64), 'width')
    check(fits(data['default'],64), 'default width')
    return rows,data['default']

def ir_lean(model):
    rows,d = model
    terms = [f'⟨{i},' + ('none' if b is None else f'some {b}') + f',{v}⟩' for i,b,v in rows]
    return ('\nnamespace FsaPriority\ndef model (r : Fin 8) (m : Fin 256) := run r m '
            +str(d)+' ['+','.join(terms)+']\nend FsaPriority\n')

def emit(model, out):
    rows,d = model
    out = Path(out)
    out.mkdir(exist_ok=False)
    c=['unsigned int fsa_select(unsigned int rx, unsigned int basic) {',
       '    if (rx > 7u || basic > 255u) return 0u;']
    sv=['module fsa_select(input wire [2:0] rx, input wire [7:0] basic, output wire [5:0] rate);',
        '  assign rate =']
    for i,b,v in rows:
        test='1u' if b is None else f'((basic & {1<<b}u) != 0u)'
        bit="1'b1" if b is None else f'basic[{b}]'
        c.append(f'    if (rx >= {i}u && {test}) return {v}u;')
        sv.append(f"    ((rx >= 3'd{i}) && {bit}) ? 6'd{v} :")
    c += [f'    return {d}u;', '}']
    sv += [f"    6'd{d};", 'endmodule']
    for name,lines in [('select.c',c),('select.sv',sv)]:
        (out/name).write_bytes(('\n'.join(lines)+'\n').encode('ascii'))

def main():
    import argparse
    from . import priority_readback as rb
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('operation',choices=['lower','emit','read-c','read-rtl'])
    p.add_argument('input',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    if a.operation=='emit':
        emit(load(a.input),a.output)
        return
    if a.operation=='lower':
        value=ir_lean(load(a.input))
    else:
        value=(rb.c if a.operation=='read-c' else rb.rtl)(a.input)
    with a.output.open('x') as dest:
        dest.write(value)

if __name__=='__main__':
    main()
