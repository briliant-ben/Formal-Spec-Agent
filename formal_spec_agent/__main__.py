"""Stable CLI; no protocol rules or provider calls hidden in validation."""
import sys


def main():
    if len(sys.argv) > 1 and sys.argv[1] in ('lean-check', 'lean-verify') and '--protocol' in sys.argv[2:]:
        from .lean_protocol import main as protocol
        return protocol(sys.argv[2:], verify=sys.argv[1] == 'lean-verify')
    if len(sys.argv) > 1 and sys.argv[1] == 'lean-timed-check':
        from .lean_timed_check import main as timed
        return timed(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='lean-batch-run':
        from .lean_batch_native import main as batch
        return batch(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='lean-machine-run':
        from .lean_machine_native import main as machine
        return machine(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='lean-types':
        from .lean_typed import type_main
        return type_main(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='lean-native':
        from .lean_native import main as native
        return native(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] in ('lean-plan', 'lean-check', 'lean-verify'):
        from .lean_backend import main as check, verify_main, plan_main
        return {'lean-plan':plan_main, 'lean-check':check, 'lean-verify':verify_main}[sys.argv[1]](sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'compose':
        from .compose import main as compose
        return compose(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'codegen-lib':
        from .codegen_lib import main as codegen_lib
        return codegen_lib(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'system-codegen':
        from .system_codegen import main as system_codegen
        return system_codegen(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'nfr-check':
        from .nfr_static import main as nfr_check
        return nfr_check(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'tv-frontend':
        from .tv_c_frontend import main as tv_frontend
        return tv_frontend(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'tv-inventory':
        from .tv_inventory import main as tv_inventory
        return tv_inventory(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'tv-check':
        from .tv_check import main as tv_check
        return tv_check(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'tv-system-check':
        from .tv_system_check import main as tv_system_check
        return tv_system_check(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'tv-runtime-cbmc':
        from .tv_runtime_cbmc import main as tv_runtime_cbmc
        return tv_runtime_cbmc(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'bounds-cert':
        from .lean_bounds_cert import main as bounds_cert
        return bounds_cert(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'campaign':
        from .campaign import main as campaign
        return campaign(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == 'propose':
        from .proposals import main as propose
        return propose(sys.argv[2:])
    from protocol_lab.pipeline.__main__ import main as pipeline
    return pipeline()


if __name__ == '__main__':
    raise SystemExit(main())
