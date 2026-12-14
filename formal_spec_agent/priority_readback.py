"""Fail-closed readers of two whole, flat, unsigned priority source languages.
The readers do not import the emitter or consult a model. Clang and Yosys
are independent checks on the compiler interpretation of these tiny grammars.
"""
import re

def lines(path):
    raw=path.read_bytes()
    if len(raw)>32768 or not raw.isascii() or any(x<32 and x not in (9,10) for x in raw):
        raise ValueError('source encoding or size')
    return [s.strip() for s in raw.decode('ascii').splitlines() if s.strip()]

def require(ok):
    if not ok:
        raise ValueError('outside reviewed syntax')

def lit(x,width):
    require(re.fullmatch(r'0|[1-9][0-9]*',x) and len(x)<=10 and int(x)<2**width)
    return x

def c(path):
    s=lines(path)
    require(5<=len(s)<=36 and s[0]=='unsigned int fsa_select(unsigned int rx, unsigned int basic) {'
            and s[-1]=='}')
    guard=re.fullmatch(r'if \(rx > ([0-9]+)u \|\| basic > ([0-9]+)u\) return 0u;',s[1])
    require(guard)
    rx,mask=[lit(x,32) for x in guard.groups()]
    ret=re.fullmatch(r'return ([0-9]+)u;',s[-2])
    require(ret)
    chain='.ret '+lit(ret[1],32)
    for line in reversed(s[2:-2]):
        m=re.fullmatch(r'if \(rx (>=|>) ([0-9]+)u && (?:1u|\(\(basic & ([0-9]+)u\) != 0u\))\) return ([0-9]+)u;',line)
        require(m)
        op,lo,b,v=m.groups()
        cond='none' if b is None else '(some '+lit(b,32)+')'
        chain=f'.branch {str(op==">").lower()} {lit(lo,32)} {cond} {lit(v,32)} ({chain})'
    return f'\nnamespace FsaPriority\ndef readC : CFunction := ⟨{rx},{mask},{chain}⟩\nend FsaPriority\n'

def rtl(path):
    s=lines(path)
    require(5<=len(s)<=36 and s[0]=='module fsa_select(input wire [2:0] rx, input wire [7:0] basic, output wire [5:0] rate);'
            and s[1]=='assign rate =' and s[-1]=='endmodule')
    last=re.fullmatch(r"6'd([0-9]+);",s[-2])
    require(last)
    expr='.constant '+lit(last[1],6)
    for line in reversed(s[2:-2]):
        m=re.fullmatch(r"\(\(rx (>=|>) 3'd([0-9]+)\) && (?:1'b1|basic\[([0-9]+)\])\) \? 6'd([0-9]+) :",line)
        require(m)
        op,lo,sel,y=m.groups()
        tap='none' if sel is None else '(some '+lit(sel,3)+')'
        expr=f'.mux {str(op==">").lower()} {lit(lo,3)} {tap} {lit(y,6)} ({expr})'
    return '\nnamespace FsaPriority\ndef readRTL : Net := '+expr+'\nend FsaPriority\n'
