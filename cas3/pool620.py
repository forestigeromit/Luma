#!/usr/bin/env python3
"""Share nearby SH PC-relative address constants in the final LTO assembly.

Only an aligned .long with an unmodified symbol or integer can be shared.
Every reference to a removed address label must be a direct mov.l.
A short BRA can reach an identical register-restore suffix. Short BSRs
can call local SH C functions within range without loading an address.
Calls to more distant local functions may share an indirect jump.
Verify all assembled layouts including loads, register sequences,
branch encodings and delay slots before the final pass.
"""
from bisect import bisect_left
from collections import Counter, defaultdict
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


LABEL = re.compile(rb'\.L[0-9]+\b')
SLOT = re.compile(rb'(?m)^(\.L(?:addr731_)?[0-9]+):\n\t\.long\t(_[A-Za-z0-9_.$]+|\.LC[0-9]+|-?[0-9]+)\n')
USE = re.compile(rb'(?m)^\tmov\.l\t(\.L(?:addr731_)?[0-9]+),r([0-9]+)\n')
LOCAL = re.compile(rb'(?m)^([0-9a-fA-F]+) [tT] (\.L(?:pad748_|half739_|edge734_|pool620_|via731_|addr731_|go731_|push730_|ret722_|near728_|FB|)[0-9]+)$')



# SH3 restores PR and a sequence of callee-saved registers before RTS.
# Only debug metadata may separate these instructions. In particular,
# do not match across a branch target, alignment or assembler directive.
DEBUG = rb'(?:\t\.cfi_(?:restore|def_cfa_offset) [0-9]+|\.LVL[0-9]+:)\n'
POP = rb'\tmov\.l\t@r15\+,r(?:1[0-4]|[89])\n'
RESTORE = rb'\tlds\.l\t@r15\+,pr\n'
RTS = rb'\trts\t\n'
# In an odd-length return, the stack adjustment or register copy
# directly before LDS may occupy BRA's delay slot. It is executed at
# the source so the destination need not have the same frame size.
REG = rb'r(?:1[0-4]|[0-9])'
UNSTACK = rb'\tadd\t(?:#[0-9]+|'+REG+rb'),r15\n'
COPY = rb'\tmov\t'+REG+rb',r0\n'
EARLY = rb'(?:'+UNSTACK+rb'|'+COPY+rb')'
PREFIX = rb'(?:'+EARLY+rb'(?:'+DEBUG+rb')*)?'
FINAL = rb'(?:'+POP+rb'|'+UNSTACK+rb'|\tnop\n)'
EPILOGUE = PREFIX + RESTORE + rb'(?:'+DEBUG+rb'|'+POP+rb')*'+RTS+FINAL
LEAVE = re.compile(rb'(?m)^'+EPILOGUE)
STEP = re.compile(rb'|'.join([EARLY, RESTORE, FINAL, RTS]))
RETURN = re.compile(rb'(?m)^(\.Lret722_[0-9]+):\n(' + EPILOGUE + rb')')
NOP = b'\x00\x09'
LDS_PR = b'\x4f\x26'


def epilogues(body):
    if b'.Lret722_' in body:
        raise ValueError('Reserved SH return label')
    # Do not move an instruction that could be entered by adding an
    # offset to a label, or by branching to a debug label.
    if (re.search(rb'\.LVL[0-9]+(?![\d:])',body) or
            re.search(rb'\.L[0-9]+\s*[+-]\s*[0-9]+',body)):
        return body
    def mark(m):
        return b'.Lret722_%d:\n' % m.start()+m[0]
    return LEAVE.sub(mark,body)


def word(op):
    if op.startswith((b'\tadd\t',b'\tmov\t')):
        src=op.split(b'\t')[2].split(b',')[0]
        value=int(src[1:])
        if op.startswith(b'\tmov'): return bytes((0x60,16*value+3))
        if src.startswith(b'r'): return bytes((0x3f,16*value+12))
        return bytes((0x7f,value))
    if op==b'\tnop\n': return NOP
    if op.startswith(b'\tlds'): return LDS_PR
    if op.startswith(b'\trts'): return b'\x00\x0b'
    return bytes((0x60+int(op.rsplit(b'r',1)[1]),0xf6))


def delayed(code,p):
    if p<2: return False
    n=int.from_bytes(code[p-2:p],'big')
    return (n>>12 in (10,11) or n>>8 in (0x8d,0x8f) or
            n in (0x000b,0x002b) or (n&0xf0ff) in (0x400b,0x402b,0x0003,0x0023))


def fold_returns(body,pos,code):
    # Choose a full return sequence as the anchor of each local group.
    # Share suffixes only. A redirected return may never be a target.
    seq, nearby = {}, defaultdict(list)
    for m in RETURN.finditer(body):
        name=m[1]
        p=pos[name]
        ops=tuple(map(word,STEP.findall(m[2])))
        if delayed(code,p): continue
        if code[p:p+2*len(ops)]!=b''.join(ops):
            raise ValueError(('Unexpected SH epilogue',name))
        seq[name]=ops
        # Three-instruction returns can be destinations of BRA even
        # though they are too short to redirect by themselves.
        for j in range(len(ops)-2):
            nearby[ops[j:]].append((p+2*j,name,j))
    anchors, jumps, removed = set(), {}, []
    # Walk in address order so each new anchor covers later sites.
    for name,ops in seq.items():
        if name in anchors: continue
        # Even deletion lengths leave the residue of every PC modulo
        # four unchanged, including PC-relative literal pools.
        for i in range(len(ops)%2,len(ops)-3,2):
            p=pos[name]+2*i
            # Never move an LDS into a branch delay slot. For an
            # initial ADD/MOV compare only the return after it. In
            # mid-restore still require the same register sequence.
            slot = NOP if ops[i]==LDS_PR else ops[i]
            start = i + (slot!=NOP)
            advance = int(i>0 and slot!=NOP)
            choices=nearby[ops[start-advance:]]
            lo=bisect_left(choices,(p-4092-2*advance,))
            hi=bisect_left(choices,(p+4099-2*advance,))
            valid=[row for row in choices[lo:hi] if row[1]!=name and row[1] not in jumps]
            if not valid: continue
            # Reuse anchors. Otherwise keep the farthest forward one.
            _,target,j=max(valid,key=lambda r:(r[1] in anchors,r[0]))
            anchors.add(target)
            jumps[name]=(i,target,j+advance,slot,ops)
            removed.extend(range(p+4,pos[name]+2*len(ops),4))
            break

    def replace(m):
        if m[1] not in jumps: return m[0]
        i,target,j,slot,_=jumps[m[1]]
        slot=STEP.findall(m[2])[i] if slot!=NOP else b'\tnop\n'
        branch=b'\tbra\t%s+%d\n' % (target,2*j) + slot
        lines=iter([None]*i+[branch])
        def shrink(op):
            line=next(lines,b'')
            return op[0] if line is None else line
        return m[1]+b':\n'+STEP.sub(shrink,m[2])
    return RETURN.sub(replace,body),jumps,removed


def check_returns(jumps,now,data):
    for name,(i,target,j,slot,ops) in jumps.items():
        p=now[name]+2*i
        dest=now[target]+2*j
        n=int.from_bytes(data[p:p+2],'big')
        disp=((n&4095)^2048)-2048
        # Reconstruct the executed sequence from the assembled bytes,
        # including the unshared prefix. Omit only BRA and a filler NOP.
        moved=data[p+2:p+4]
        prefix=data[now[name]:p]
        suffix=data[dest:dest+2*(len(ops)-i-(slot!=NOP))]
        actual=prefix+(moved if slot!=NOP else b'')+suffix
        if (n>>12!=10 or p+4+2*disp!=dest or moved!=slot or
                actual!=b''.join(ops)):
            raise ValueError(('Invalid shared return',name,target))


def tagged(src):
    """Mark use PCs temporarily; the labels never go into the final object."""
    seen = []
    def mark(m):
        name = b'.Lpool620_%d' % len(seen)
        seen.append((name, m[1], int(m[2])))
        return name + b':\n' + m[0]
    # An odd deletion is safe only if GAS already emitted two
    # bytes of alignment padding. Mark the PC before each .align.
    edges=iter(range(src.count(b'\t.align 2\n')))
    def edge(m):
        return b'.Ledge734_%d:\n'%next(edges)+m[0]
    src=re.sub(rb'(?m)^\t\.align 2\n',edge,src)
    return USE.sub(mark, src), seen


# Static libgcc and OpenLibm calls may share an indirect jump, never a
# direct BSR. A zero in the as-yet unlinked literal is not proof of the
# destination. Require a strong undefined symbol and the exact original
# R_SH_DIR32 relocation, with no addend, at every inspected layout.
RUNTIME=frozenset(b"""
___adddf3 ___subdf3 ___muldf3 ___divdf3 ___eqdf2 ___nedf2 ___ltdf2 ___gtdf2
___gedf2 ___ledf2 ___floatsidf ___fixdfsi ___sdivsi3 ___moddi3 ___divdi3
___movmemSI8 ___movmemSI12 ___movmemSI16 ___isfinite _fabs _floor _ceil
_sqrt _pow _exp _log _sin _cos _atan _atan2 _hypot _fmax _fmin
""".split())


def runtime_relocations(obj,table):
    names=RUNTIME.intersection(re.findall(rb'(?m)^ +U (_\w+)$',table))
    if not names:return {}
    dump=r"""@CMAKE_OBJDUMP@"""
    if dump.startswith('@'):dump='sh-elf-objdump'
    if not shutil.which(dump):return {}
    rows=subprocess.check_output([dump,'-r','-j','.text',obj])
    targets={}
    for offset,kind,symbol in re.findall(rb'(?m)^([0-9a-fA-F]+)\s+(R_SH_\w+)\s+(\S+)$',rows):
        address=int(offset,16)
        if address in targets:raise ValueError(('Ambiguous SH relocation',address))
        if kind==b'R_SH_DIR32' and symbol in names:targets[address]=symbol
    return targets


def place(body, tail, tools, flags, work, runtime=None, halves=False):
    assembler, nm, copy = tools
    text, uses = tagged(body)
    if halves:
        ids=iter(range(text.count(b'\tmov.w\t.L')))
        text=HALF_LOAD.sub(lambda m:b'.Lhalf739_%d:\n'%next(ids)+m[0],text)
    path = work/'pass.s'
    obj = work/'pass.o'
    binary = work/'text.bin'
    path.write_bytes(text+tail)
    subprocess.run([assembler, *flags, '-L', '-o', obj, path], check=True)
    table = subprocess.check_output([nm, '-an', obj])
    pos = {name:int(addr,16) for addr,name in LOCAL.findall(table)}
    if runtime is not None:
        runtime.clear()
        runtime.update(runtime_relocations(obj,table))
    subprocess.run([copy, '-j', '.text', '-O', 'binary', obj, binary], check=True)
    code = binary.read_bytes()
    for name,target,reg in uses:
        at = pos[name]
        if at+1>=len(code) or code[at] != 0xd0+reg or (
                (at//4+1)*4 + 4*code[at+1] != pos[target]):
            raise ValueError(('Unexpected PC-relative load', name, target))
    return pos, uses, code


# For this SH GCC ABI, r0 and r1 are caller-clobbered and carry no
# arguments. A short BSR can replace MOV.L symbol,Rn ... JSR @Rn only
# when no path can enter between them and no operation uses Rn, including
# the delay slot. Do not transform references to other sections, assembly
# entry points, interposable/global symbols or callees outside this unit.
FUNCTION = re.compile(rb'(?m)^\t\.type\t(_[\w.$]+), @function\n\1:\n(\.LFB\d+):\n'
                      rb'(?:\t\.(?:file|loc) [^\n]*\n)*\t\.cfi_startproc\n')
TRACE = rb'(?:\t\.loc [^\n]*|\.LVL\d+:)\n'
PLAIN = rb'\t(?:mov(?:\.[blw])?|add|sub|ext[us]\.[wb]|neg|not|and|or|xor|shll2)\t[^\n]*\n'
# A compiler-generated lexical scope label with no executable-text
# references is metadata, just like .LVL. The two unwind directives
# below do not emit instructions either. Saving PR before the call
# is safe only in the gap, never as a candidate for the delay slot.
CALL_META = (rb'(?:'+TRACE+rb'|(?:\.LB[BE]\d+:|\t\.cfi_(?:def_cfa_offset \d+|'
             rb'offset \d+, -\d+))\n)')
CALL_GAP = rb'(?:'+CALL_META+rb'|\tsts\.l\tpr,@-r15\n)'
CALL_REF = re.compile(rb'\.L(?:VL|B[BE])[0-9]+(?![\d:])')
BARRIER = re.compile(rb'(?m)^\t\.(?!loc |cfi_)')


# A full SH prologue saves r8..r14, then the incoming PR. Save r8 at
# the call site and use it for PR across BSR. Restore r8 in the RTS slot
# so even a still-live incoming register has exactly its earlier value.
# Each island precedes a function, never a literal pool or branch target.
PUSH = tuple(b'\tmov.l\tr%d,@-r15\n'%r for r in range(8,15))
SAVE = b'\tsts.l\tpr,@-r15\n'
ISLAND = b''.join(PUSH[2:])+PUSH[0]+b'\trts\t\n\tmov.l\t@(28,r15),r8\n'
THUNK = b''.join(bytes((0x2f,16*r+6)) for r in (10,11,12,13,14,8))+b'\x00\x0b\x58\xf7'
META = re.compile(rb'(?:\t\.loc [^\n]*|\.L(?:VL|BB|BE)\d+:)\n')
ARG = rb'(?:r(?:1[0-4]|[0-9])|#-?\d+)'
MOVE = re.compile(rb'\t(?:mov\t'+ARG+rb',r\d+|mov\.[lw]\t\.L\d+,r\d+|'
                  rb'(?:add|sub|or|and|xor|cmp/(?:eq|gt|ge|hi|hs)|tst)\t'+ARG+rb',r\d+|'
                  rb'(?:extu\.[wb])\tr\d+,r\d+|(?:cmp/(?:pz|pl)|shll2?|shlr16)\tr\d+)\n')
CFI = b''.join(b'\t.cfi_def_cfa_offset %d\n\t.cfi_offset %d, -%d\n'%(4*k,r,4*k)
               for k,r in enumerate((8,9,10,11,12,13,14,17),1))
LITERAL = re.compile(rb'\tmov\.([lw])\t(\.L\d+),r(\d+)\n')


def setup_arg(raw,pc,pos,label):
    # The SH assembler recomputes the displacement of a moved literal
    # load. Its opcode, register and resolved target must still agree.
    if label is None:return raw
    offset=raw[1]
    load=raw[0]>>4
    dest=(pc//4+1+offset)*4 if load==13 else pc+4+2*offset
    if load not in (9,13) or dest!=pos[label]:
        raise ValueError(('Invalid SH frame load',pc,label))
    return raw[0],label


def frame_prefix(text, pc, code, pos):
    lines=[]
    ops=[]
    if b''.join(row for row in text.splitlines(True) if row.startswith(b'\t.cfi_'))!=CFI:
        return None
    i=0
    for line in text.splitlines(keepends=True):
        if META.fullmatch(line): lines.append(line);continue
        at=pc+2*i
        if line==SAVE: break
        if i<7 and line==PUSH[i]:
            if code[at:at+2]!=bytes((0x2f,16*(8+i)+6)): return None
            i+=1
            continue
        if re.fullmatch(rb'\t\.cfi_(?:def_cfa_offset \d+|offset \d+, -\d+)\n',line):
            continue
        if (not MOVE.fullmatch(line) or b'r15' in line or
                any(int(r)>=8+i for r in re.findall(rb'\br(\d+)\b',line))): return None
        literal=LITERAL.fullmatch(line)
        label=literal[2] if literal else None
        ops.append(setup_arg(code[at:at+2],at,pos,label))
        lines.append(line)
        pc+=2
    if i!=7 or code[at:at+2]!=b'\x4f\x22':return None
    return b''.join(lines),ops


def fold_frames(body,pos,code):
    if (b'.Lpush730_' in body or b'#APP' in body or
        re.search(rb'\.L[0-9]+\s*[+-]\s*[0-9]+',body) or
        re.search(rb'\.L(?:VL|BB|BE)\d+(?![\d:])',body)):return body,{}
    sites=[]
    for f in FUNCTION.finditer(body):
        p=pos.get(f[2])
        if p is None or body[f.start()-10:f.start()]!=b'\t.align 1\n':continue
        j=body.find(SAVE,f.end(),f.end()+1700)
        if j<0: continue
        end=j+len(SAVE)+len(b'\t.cfi_def_cfa_offset 32\n\t.cfi_offset 17, -32\n')
        if body[j+len(SAVE):end]!=b'\t.cfi_def_cfa_offset 32\n\t.cfi_offset 17, -32\n': continue
        limit=body.find(b'\t.cfi_endproc\n',f.end())
        if limit<end or b'\tpr,' in body[end:limit]:continue
        line=frame_prefix(body[f.end():end],p,code,pos)
        if line is not None:sites.append((p,f,end,line))
    # BSR reaches +/-4096. Keep headroom for the island itself and
    # greedy grouping. Shrinking each function only reduces distances.
    edits=[]
    calls={}
    i=0
    blocks=[x[0] for x in sites]
    while i<len(sites):
        a=bisect_left(blocks,blocks[i]+4020)-1
        end=bisect_left(blocks,blocks[a]+4020)
        if end-i>=3:
            label=b'.Lpush730_%d'%i
            origin=sites[a][1].start()
            edits.append((origin,origin,label+b':\n'+ISLAND))
            for _,entry,j,(line,ops) in sites[i:end]:
                calls[entry[2]]=label,ops
                instr=PUSH[0]+b'\tsts\tpr,r8\n\tbsr\t'+label+b'\n'+PUSH[1]
                edits.append((entry.end(),j,instr+CFI+line))
        i=end
    if not calls:return body,calls
    chunks=[]
    last=0
    for a,b,new in sorted(edits):
        if a<last: raise ValueError('Overlapping SH frames')
        chunks.extend((body[last:a],new))
        last=b
    return b''.join(chunks)+body[last:],calls

def check_frames(frames,pos,code,check_args=False):
    for entry,(target,ops) in frames.items():
        p=pos[entry]
        q=pos[target]
        n=int.from_bytes(code[p+4:p+6],'big')
        disp=((n&4095)^2048)-2048
        if (code[p:p+4]!=b'\x2f\x86\x08\x2a' or n>>12!=11 or
            p+8+disp*2!=q or code[p+6:p+8]!=b'\x2f\x96' or code[q:q+16]!=THUNK):
            raise ValueError(('Corrupt SH frame',entry,target))
        if check_args:
            for i,op in enumerate(ops):
                at=p+8+2*i
                label=op[1] if isinstance(op,tuple) else None
                if setup_arg(code[at:at+2],at,pos,label)!=op:
                    raise ValueError(('SH frame argument mismatch',entry,i))




# A far call can share its indirect jump with neighbouring calls of
# the same C function. Keep the same symbol, JSR
# delay instruction and return point. BSR sets PR, JMP leaves it intact.
# Each helper is outside every function. Two adjacent six-byte helpers
# can share alignment before their two four-byte literals, saving four
# bytes per pair. A single helper occupies twelve bytes.
# Bare, aligned function entries are the only insertion points.
PAD=b'\tnop\t! LUMA734\n'

# These single instructions do not access PR/PC or memory. They may
# run in BSR's slot before the helper reloads the target register.
# Check their original machine code, not just the assembly spelling.
SIMPLE = (rb'\t(?:(?:mov|extu\.[wb])\t'+REG+rb'|(?:mov|add)\t#-?\d+)'
          rb','+REG+rb'\n')
READY=re.compile(rb'(?m)^('+SIMPLE+rb')(?:'+TRACE+rb')*(?=\tmov\.l\t\.L[0-9]+,r[01]\n)')


def simple_word(line):
    op,operands=line.strip().split(b'\t')
    lhs,rhs=operands.split(b',')
    a=int(lhs[1:])
    b=int(rhs[1:])
    if lhs.startswith(b'#'):
        if not -128<=a<=127:raise ValueError(('SH immediate out of range',line))
        return bytes(((0xe0 if op==b'mov' else 0x70)+b,a&255))
    opcode={b'mov':3,b'extu.b':12,b'extu.w':13}[op]
    return bytes((0x60+b,16*a+opcode))


# These register instructions neither branch nor observe PC/PR. The
# MOV.L target register must remain unused through the JSR delay slot.
ARITH = (rb'\t(?:(?:mul\.l|dmul[us]\.l|movt|shll(?:16|8)?|shlr(?:16|8|2)?|'
         rb'shar|shld|addc|subc|negc|cmp/(?:eq|hi|hs|gt|ge|pl|pz)|tst|rotcl|'
         rb'rotcr|swap\.[bw]|xtrct|shad)\t[^\n]*|sts\tmac[lh],r\d+)\n')
FAR_OP = rb'(?:'+PLAIN+rb'|'+ARITH+rb')'
# The target register is restored exactly for r2..r14 and for all
# external calls, including runtime helpers. The only interchangeable
# registers are r0/r1 at the entry to a local ordinary C function
# (same ABI restriction as short_calls).
# Do not touch r15, the stack pointer. Neither setup nor the delay
# instruction may observe the selected register.
# Count metadata in this fixed search bound. Actual PCs below count
# assembled instructions only. Near calls still require r0 or r1.
CALL_PAIR = re.compile(rb'(?P<gap>(?:'+CALL_GAP+rb'|'+FAR_OP+rb'){0,56})'
                      rb'\tjsr\t@r(1[0-4]|[0-9])\n(?:'+TRACE+rb')*(?P<delay>'+FAR_OP+rb'|\tnop\n)')


def far_calls(body,pos,uses,code,slots,runtime):
    if (re.search(rb'\.L(?:via|go|addr)731_',body) or
            b'#APP' in body or CALL_REF.search(body)):
        return body,{},{}
    entries=list(FUNCTION.finditer(body))
    starts=[m.end() for m in entries]
    ends=[m.start() for m in re.finditer(rb'(?m)^\t\.cfi_endproc\n',body)]
    local={m[1]:m[2] for m in entries if m[2] in pos}
    for name in re.findall(rb'(?m)^\t\.(?:global|globl|weak)\s+([^\n]+)',body):
        local.pop(name,None)
    anchors=[(pos[m[2]],m.start()) for m in entries if m[2] in pos and
             body[m.start()-10:m.start()]==b'\t.align 1\n']
    ready={m.end():m for m in READY.finditer(body)}
    copies=0
    groups=defaultdict(list)
    for m,(pc,name,r) in zip(USE.finditer(body),uses):
        symbol=slots.get(name)
        if r>14 or symbol is None:continue
        p=pos[pc]
        if symbol in local:
            if abs(pos[local[symbol]]-p)<=4250:continue
        elif runtime.get(pos[name])!=symbol or any(code[pos[name]:pos[name]+4]):
            continue
        if delayed(code,p):continue
        t=CALL_PAIR.match(body,m.end())
        if not t or int(t[2])!=r or b'.L' in t['delay']:continue
        gap=re.sub(CALL_META,b'',t['gap'])
        if re.search(rb'\br%d\b'%r,gap+t['delay']):continue
        start=bisect_left(starts,m.end())
        stop=bisect_left(ends,m.start())
        if not start or (stop and ends[stop-1]>starts[start-1]):continue
        j=p+2+2*gap.count(b'\n')
        if code[j:j+2]!=bytes((64+r,11)):raise ValueError('Unexpected SH far call')
        move=ready.get(m.start()) if j==p+2 and t['delay']==b'\tnop\n' else None
        if move and (p<2 or delayed(code,p-2)):move=None
        # Check the original register through the delay slot above.
        # The shared helper only writes its register AFTER that slot.
        key=0 if r==1 and symbol in local else r
        groups[symbol,key].append((j,m,m.end()+len(t['gap']),code[j+2:j+4],move,t))
    calls,helpers={},{}
    edits=[]
    locations=[]
    islands=defaultdict(list)
    reach={}
    owner={}
    removed=set()
    # Allow 296 bytes of headroom for other jumps and frame entries. A near direct
    # call needs no helper. Use only repeated calls to the same symbol.
    changed=0
    for (symbol,key),items in groups.items():
        i=0
        while i+2<=len(items):
            a=bisect_left(anchors,(items[i][0]+3800,))-1
            if a<0 or anchors[a][0]<items[i][0]-3800:
                i+=1
                continue
            p,origin=anchors[a]
            end=bisect_left(items,(p+3800,))
            if end-i<2 or (end-i==2 and items[i+1][0]-items[i][0]<1050):
                i+=1
                continue
            # Preserve even r1 when every site in this group uses it.
            r=1 if key==0 and all(t[2]==b'1' for *_,t in items[i:end]) else key
            name=b'.Lvia731_%d'%len(helpers)
            addr=b'.Laddr731_%d'%len(helpers)
            helpers[name]=(addr,local.get(symbol,symbol),r)
            head=name+b':\n\tmov.l\t%s,r%d\n\tjmp\t@r%d\n\tnop\n'%(addr,r,r)
            data=addr+b':\n\t.long\t'+symbol+b'\n'
            islands[origin,p].append((head,data))
            reach[head]=items[end-1][0]-3800
            owner[head]=symbol
            for j,m,start,slot,move,t in items[i:end]:
                if int(t[2])!=r:
                    if r!=0 or t[2]!=b'1' or symbol not in local:
                        raise ValueError('Nonvolatile or external SH helper change')
                    changed+=1
                if move:
                    if code[j-4:j-2]!=simple_word(move[1]) or slot!=NOP:
                        raise ValueError('Unexpected SH pre-call setup')
                    copies+=1
                    locations.append(move.span(1))
                    edits.append((*t.span('delay'),move[1]))
                    slot=code[j-4:j-2]
                tag=b'.Lgo731_%d'%len(calls)
                calls[tag]=name,slot
                edits.append((start,start+len(b'\tjsr\t@r%d\n'%r),tag+b':\n\tbsr\t'+name+b'\n'))
                locations.append((m.start(),m.end()))
                removed.add(m.start())
            i=end
    if not calls:return body,{},{}
    if changed:
        print('SH: shared %d local r1 calls with r0 helpers'%changed,file=sys.stderr)
    if copies:
        print('SH: filled %d far-call NOP slots with register operations'%copies,file=sys.stderr)
    # Keep the same callers, target register and reach. Prefer a
    # function boundary where another address load could share
    # the helper's literal. Only layout changes, not instructions.
    active=defaultdict(list)
    for m,(pc,label,r) in zip(USE.finditer(body),uses):
        sym=slots.get(label)
        if sym and m.start() not in removed:
            active[sym].append(pos[pc])
    placed=defaultdict(list)
    relocated=0
    for key,block in sorted(islands.items()):
        origin,p=key
        for head,data in block:
            sym=owner[head]
            loads=active[sym]
            low=bisect_left(loads,reach[head]-960)
            high=bisect_left(loads,p+900)
            best=key
            cost=9999
            for x in loads[low:high]:
                j=bisect_left(anchors,(max(x,reach[head]),))
                if j==len(anchors):continue
                q,at=anchors[j]
                if q>p or q-x>960 or q%4 or len(placed[at,q])>=16:continue
                if q-x<cost:
                    cost=q-x
                    best=at,q
            relocated+=best!=key
            placed[best].append((head,data))
    islands=placed
    if relocated:print('SH: relocated %d helpers near existing loads'%relocated,file=sys.stderr)
    # Pair the spare helper at an odd-sized aligned island with
    # another spare just to its left. Stay in the original range
    # of every call. Only one (12-byte) helper can enter an island.
    spare=None
    pairs=0
    for origin,p in sorted(islands,reverse=True):
        block=islands[origin,p]
        if p%4 or len(block)%2==0:continue
        if spare and reach[spare[-1][0]]<=p:
            block.append(spare.pop())
            pairs+=1
            spare=None
        else:
            # The helper with the earliest lower bound has the best
            # chance of reaching the previous odd group.
            block.sort(key=lambda pair:-reach[pair[0]])
            spare=block
    if pairs:
        print('SH: paired %d spare helpers'%pairs,file=sys.stderr)
    for (origin,p),helpers_at in islands.items():
        if not helpers_at:continue
        lines=[]
        filler=b'\tnop\n'
        for i,(head,data) in enumerate(helpers_at):
            if p%4:
                lines.extend([head,data,filler])
            elif i%2:
                prior,word=helpers_at[i-1]
                lines.extend([prior,head,word,data])
            elif i+1==len(helpers_at):
                lines.extend([head,filler,data])
        edits.append((origin,origin,b''.join(lines)+b'\t.align 1\n'))
    barriers=[m.start() for m in BARRIER.finditer(body)]
    # Pair removals between alignment barriers as in short_calls.
    pending=None
    for start,end in sorted(locations):
        region=bisect_left(barriers,start)
        if pending==region:
            edits.append((start,end,b''))
            edits[-2]=edits[-2][:2]+(b'',)
            pending=None
        else:
            edits.append((start,end,PAD))
            pending=region
    pieces=[]
    last=0
    for a,b,text in sorted(edits):
        if a<last:raise ValueError('Overlapping SH helpers')
        pieces.extend((body[last:a],text))
        last=b
    return b''.join(pieces)+body[last:],calls,helpers


def check_far(calls,helpers,pos,code,runtime=None):
    check_calls(calls,pos,code)
    for name,(addr,dest,r) in helpers.items():
        p,q=pos[name],pos[addr]
        target=int.from_bytes(code[q:q+4],'big')
        # A pooled literal can be up to 1020 bytes beyond the PC base.
        disp=(q-p//4*4-4)//4
        if q<p+6 or q%4 or not 0<=disp<=255:
            raise ValueError(('Unreachable SH far literal',name,addr))
        expected=bytes((0xd0+r,disp,0x40+r,0x2b,0,9))
        if dest in RUNTIME:
            if not runtime or runtime.get(q)!=dest or target:
                raise ValueError(('Invalid SH runtime relocation',name,addr,dest,target))
        elif target!=pos[dest]:
            raise ValueError(('Invalid SH local address',name,addr,dest,target,pos[dest]))
        if code[p:p+6]!=expected:
            raise ValueError(('Invalid SH far helper',name,addr,dest,code[p:p+6]))


def short_calls(body,pos,uses,code,slots):
    if (b'.Lnear728_' in body or b'#APP' in body or
            CALL_REF.search(body)): return body,{}
    entries=list(FUNCTION.finditer(body))
    local={m[1]:m[2] for m in entries}
    starts=[m.end() for m in entries]
    ends=[m.start() for m in re.finditer(rb'(?m)^\t\.cfi_endproc\n',body)]
    for name in re.findall(rb'(?m)^\t\.(?:global|globl|weak)\s+([^\n]+)',body):
        local.pop(name,None)
    calls={}
    edits=[]
    ready={m.end():m for m in READY.finditer(body)}
    barriers=[m.start() for m in BARRIER.finditer(body)]
    pending=None
    for m,(pc,name,r) in zip(USE.finditer(body),uses):
        if r>1 or name not in slots or slots[name] not in local: continue
        dst=local[slots[name]]
        p=pos[pc]
        if dst not in pos or delayed(code,p): continue
        if abs(pos[dst]-p)>4150: continue
        enter=bisect_left(starts,m.end())
        leave=bisect_left(ends,m.start())
        if not enter or (leave and ends[leave-1]>starts[enter-1]): continue
        t=CALL_PAIR.match(body,m.end())
        if not t or int(t[2])!=r or b'.L' in t['delay']: continue
        gap=re.sub(CALL_META,b'',t['gap'])
        if re.search(rb'\br%d\b'%r,gap+t['delay']): continue
        j=p+2+2*gap.count(b'\n')
        if not -4096<=pos[dst]-j-4<=4094: continue
        if code[j:j+2]!=bytes((64+r,11)):
            raise ValueError('Expected SH indirect call')
        tag=b'.Lnear728_%d'%len(calls)
        slot=code[j+2:j+4]
        move=ready.get(m.start()) if j==p+2 and t['delay']==b'\tnop\n' else None
        if move and p>=2 and not delayed(code,p-2):
            if code[p-2:p]!=simple_word(move[1]) or slot!=NOP:
                raise ValueError('Unexpected SH direct-call setup')
            slot=code[p-2:p]
            edits.append((*move.span(1),PAD))
            edits.append((*t.span('delay'),move[1]))
        calls[tag]=(dst,slot)
        start=m.end()+len(t['gap'])
        edits.append((start,start+len(b'\tjsr\t@r0\n'),tag+b':\n\tbsr\t'+dst+b'\n'))
        # Remove pairs of address loads within a single uninterrupted
        # instruction region. Every literal stays four-byte aligned and
        # the displacement of a surviving load can only get shorter.
        block=bisect_left(barriers,m.start())
        if pending is not None and pending[0]==block:
            edits.append((m.start(),m.end(),b''))
            edits[pending[1]]=edits[pending[1]][:2]+(b'',)
            pending=None
        else:
            pending=(block,len(edits))
            edits.append((m.start(),m.end(),PAD))
    if not calls: return body,calls
    chunks=[]
    last=0
    for a,b,repl in sorted(edits):
        if a<last: raise ValueError('Overlapping SH direct calls')
        chunks.extend((body[last:a],repl))
        last=b
    chunks.append(body[last:])
    return b''.join(chunks),calls


def trim_calls(body,pos,mark=False):
    # These NOPs were left in place to keep the alignment of far-call
    # helpers while direct branches were being selected. Pair any
    # remaining pads within their instruction region. A single NOP
    # can also be discarded immediately before a 4-byte alignment
    # barrier only if the former 2-byte pad also disappears. Thus
    # no displacement can grow, even at the signed BSR limit.
    carry={}
    edge=0
    pending=None
    gone=set()
    barrier=rb'^\t\.(?!loc |cfi_|short\t|word\t)[^\n]*\n'
    for m in re.finditer(rb'(?m)^'+re.escape(PAD)+rb'|'+barrier,body):
        if m[0]==PAD:
            if pending is None:
                pending=m.start()
                continue
            gone.add(pending)
            gone.add(m.start())
        elif m[0]==b'\t.align 1\n' and POOL.match(body,m.start()):
            # A closed sequence of 16-bit literals begins on an SH
            # instruction boundary. Its alignment is already satisfied.
            # Defer the pad decision to the following .align 2.
            continue
        elif m[0]==b'\t.align 2\n':
            if pending is not None and pos[b'.Ledge734_%d'%edge]%4==2:
                gone.add(pending)
            elif pending is not None and mark:carry[pending]=edge
            edge+=1
        pending=None
    def replace(m):
        if m.start() in gone:return b''
        if m.start() in carry:return b'.Lpad748_%d:\n\tnop\n'%carry[m.start()]
        return b'\tnop\n'
    return re.sub(re.escape(PAD),replace,body)


def check_calls(calls,pos,code):
    for label,(target,slot) in calls.items():
        p=pos[label]
        n=int.from_bytes(code[p:p+2],'big')
        disp=((n&4095)^2048)-2048
        if n>>12!=11 or p+4+2*disp!=pos[target] or code[p+2:p+4]!=slot:
            raise ValueError(('Incorrect SH direct call',label,target))


def assign_words(slots, uses, pos, skipped):
    """Cover loads in address order with the last available equal word.

    Sharing a suffix only deletes multiples of four, so the PC residue
    stays fixed. After each pass, try again on the smaller layout. Keep
    only surviving labels as candidates, which makes this monotone.
    """
    gone = set()
    for _ in range(8):
        deleted = sorted(skipped+[pos[k] for k in gone])
        def pc(label):
            p=pos[label]
            return p-4*bisect_left(deleted,p)
        values=defaultdict(list)
        for name in sorted(slots,key=pos.get):
            if name not in gone:
                values[slots[name]].append((pc(name),name))
        chosen, target, keep = {}, {}, set()
        for label,name,_ in uses:
            if name not in slots: continue
            value=slots[name]
            base=(pc(label)//4+1)*4
            if value not in chosen or chosen[value][0]<base:
                options=values[value]
                j=bisect_left(options,(base+1021,))-1
                if j<0 or options[j][0]<base:
                    raise ValueError(('No reachable SH literal',name))
                chosen[value]=options[j]
                keep.add(options[j][1])
            target[label]=chosen[value][1]
        if len(keep)+len(gone)==len(slots): break
        gone=set(slots)-keep
    return target,gone


def reuse_words(slots,uses,pos,skipped,target,gone):
    """Merge equal words by relocating an intervening third word.

    The ordinary sharing pass can leave two copies of A if there is no
    A inside the overlap of the two load windows. Exchange a private B
    there with one A, then delete the other A. All three groups must
    still be reachable before any of these deletions. Removing whole
    words can only shorten the surviving forward displacements.
    """
    deleted=sorted(skipped+[pos[k] for k in gone])
    def pc(k):
        p=pos[k]
        return p-4*bisect_left(deleted,p)
    loads=defaultdict(list)
    for tag,_,_ in uses:
        if tag in target:
            loads[target[tag]].append((pc(tag)//4+1)*4)
    windows={k:(row[-1],row[0]+1020) for k,row in loads.items()}
    sites=sorted((pc(k),k) for k in loads)
    previous={}
    route={}
    contents={}
    for p,b in sites:
        value=slots[b]
        a=previous.get(value)
        previous[value]=b
        if a is None or a in route or b in route or value.startswith(b'.LC'):continue
        low=max(windows[a][0],windows[b][0])
        high=min(windows[a][1],windows[b][1])
        if low>high:continue
        left=bisect_left(sites,(low,))
        right=bisect_left(sites,(high+1,))
        for _,c in sites[left:right]:
            if c in route or slots[c]==value or slots[c].startswith(b'.LC'):continue
            first,last=windows[c]
            if first<=pc(a)<=last:keep,drop=a,b
            elif first<=p<=last:keep,drop=b,a
            else:continue
            route[a]=route[b]=c
            route[c]=keep
            contents[c]=a
            contents[keep]=c
            gone.add(drop)
            break
    for tag,k in target.items():
        if k in route:target[tag]=route[k]
    return contents


# The two bytes GAS inserts before an aligned SH literal pool are
# unreachable after a BRA, JMP or RTS and its delay instruction.
# Reuse them for one PC-relative halfword from a nearby table.
HALF_LOAD=re.compile(rb'(?m)^\tmov\.w\t(\.L\d+),r(\d+)\n')
HALF=re.compile(rb'(?m)^(\.L\d+):\n\t\.short\t(-?\d+)\n')
POOL=re.compile(rb'(?m)^(?:\t\.align 1\n(?:\.L\d+:\n\t\.short\t-?\d+\n)+)?'
                rb'(\.L\d+):\n\t\.align 2\n')


CLOSED=re.compile(rb'(?m)^\t(?:rts\t|bra\t\.L[\w+]+|jmp\t@r\d+)\n\t[a-z][^\n]*\n'
                  rb'(?:(?:\.L(?:VL|BB|BE)\d+:|\t\.(?:loc |cfi_)[^\n]*)\n)*\Z')


# An unmatched pad left by trim_calls can move from an executable
# region into alignment after a closed literal table. The table is
# never entered. No operation outside that interval moves, so the
# only possible growth of a displacement is two bytes (one aligned
# word for MOV.L/MOVA). Reject either endpoint of a tight branch.
PAD748=re.compile(rb'(?m)^(\.Lpad748_(\d+)):\n\tnop\n')


def free_pads(body,pos,data,seen):
    if (b'.Lpad748_' not in body or b'#APP' in body or CALL_REF.search(body)
        or re.search(rb'\.L\d+\s*[+-]\s*\d+',body)):
        return body,{}
    risky=set()
    for p in range(0,len(data)-1,2):
        op,v=data[p],data[p+1]
        if op>>4 in (10,11) and (op%16*256+v) in (2047,2048):
            risky.update((p,p+4+(4094 if v==255 else -4096)))
        elif op in (0x89,0x8b,0x8d,0x8f) and v in (127,128):
            risky.update((p,p+4+(254 if v==127 else -256)))
        elif (op==0xc7 or op>>4 in (9,13)) and v==255:
            risky.add(p)
    for unit,a,b in re.findall(rb'(?m)^\t\.(byte|word|short)\s+(\.L\d+)-(\.L\d+)$',body):
        if unit==b'byte' or abs(pos[b]-pos[a])>32760:
            risky.update((pos[a],pos[b]))
    risky=sorted(risky)
    tables={pos[m[1]]:m[1] for m in POOL.finditer(body)
            if seen[m[1]]==1 and CLOSED.search(body[max(0,m.start()-1024):m.start()])}
    moved={}
    def replace(m):
        edge=b'.Ledge734_'+m[2]
        p,q=pos[m[1]],pos[edge]
        if q not in tables or q%4 or p>=q or delayed(data,p):return m[0]
        if bisect_left(risky,p+1)!=bisect_left(risky,q+1):return m[0]
        if data[p:p+2]!=NOP:raise ValueError('Missing SH pad')
        moved[edge]=(p,q,tables[q])
        return m[1]+b':\n'
    return PAD748.sub(replace,body),moved


def check_pads(prior,before,now,data,moved):
    if len(before)!=len(data):raise ValueError('Unexpected SH pad size')
    end=0
    left=[]
    right=[]
    tables=set()
    for edge,(p,q,table) in moved.items():
        if p<end or now[edge]!=q-2 or now[table]!=q-2 or data[q-2:q]!=NOP:
            raise ValueError(('Unexpected SH pad shift',edge))
        left.append(p)
        right.append(q)
        tables.update((edge,table))
        end=q
    for k,p in prior.items():
        inside=bisect_left(left,p)>bisect_left(right,p+1)
        expected=p-2*(inside or k in tables)
        if now[k]!=expected:
            raise ValueError(('Unexpected SH instruction shift',k,p,now[k],expected))


def move_halves(body,seen,pos,data):
    if (b'#APP' in body or re.search(rb'\.L(?:VL|BB|BE)\d+(?![\d:])',body)
        or re.search(rb'\.L\d+\s*[+-]\s*\d+',body)):
        return body,{},0
    refs=defaultdict(list)
    for i,m in enumerate(HALF_LOAD.finditer(body)):
        p=pos[b'.Lhalf739_%d'%i]
        q=pos[m[1]]
        if data[p]!=0x90+int(m[2]) or p+4+2*data[p+1]!=q:
            raise ValueError(('Invalid SH MOV.W',m[1]))
        refs[m[1]].append(p)
    aliases={p for name,p in pos.items() if seen[name]>1 and name not in refs}
    aliases.update(p for p,n in Counter(pos[k] for k in refs).items() if n>1)
    existing=defaultdict(list)
    rows=[]
    holes=[]
    for table in POOL.finditer(body):
        name=table[1]
        if name not in pos or seen[name]!=1:continue
        if not CLOSED.search(body[max(0,table.start()-1024):table.start()]):continue
        edge=pos[name]
        words=list(HALF.finditer(body,table.start(),table.start(1)))
        start=edge-2*len(words)
        if start<4 or any(p in aliases for p in range(start,edge+edge%4,2)):continue
        branch=int.from_bytes(data[start-4:start-2],'big')
        if not (branch==11 or branch>>12==10 or branch&0xf0ff==0x402b):continue
        if any(pos.get(w[1])!=start+2*j or w[1] not in refs or seen[w[1]]!=1+len(refs[w[1]])
               for j,w in enumerate(words)):continue
        if edge%4==2:holes.append((edge,table.start(1)))
        if words:
            rows.append((edge,words))
            for w in words:existing[int(w[2])].append((pos[w[1]],edge,w.start()))
    # Lock donor and recipient tables separately. A recipient cannot
    # later donate its own value or lose the halfword used for padding.
    # MOV.W uses PC+4+2*disp8. Test every load before moving a label.
    occupied=set()
    edits=[]
    moved={}
    used=set()
    for odd in (True,False):
        for edge,words in rows:
            if (edge%4==2)!=odd or edge in occupied:continue
            # Remove one halfword and the old padding, or a pair.
            count=1 if odd else 2
            todo=[]
            for word in words:
                loads=refs[word[1]]
                left=bisect_left(holes,(max(loads)+4,))
                right=bisect_left(holes,(min(loads)+515,))
                for p,h,t in existing[int(word[2])]:
                    if h==edge or h in used or p<max(loads)+4 or p>min(loads)+514:continue
                    todo.append((h,t,word,True))
                    break
                else:
                    for h,t in holes[left:right]:
                        if h==edge or h in occupied or h in used or any(h==k for k,_,_,_ in todo):continue
                        todo.append((h,t,word,False))
                        break
                if len(todo)==count:break
            if len(todo)<count:continue
            for h,t,word,shared in todo:
                edits.append((*word.span(),b''))
                edits.append((t,t,word[1]+b':\n' if shared else word[0]))
                moved[word[1]]=int(word[2])&65535
                occupied.add(h)
            used.add(edge)
    if not edits:return body,moved,0
    out=[]
    last=0
    for a,b,text in sorted(edits):
        if a<last:raise ValueError('Overlapping SH halfword edits')
        out.extend((body[last:a],text))
        last=b
    return b''.join(out)+body[last:],moved,4*len(used)


def check_halves(body,old,prior,now,data,moved,padding=False):
    # Check every original load, even those whose own label was not
    # moved. A second label can share a destination but never a PC.
    # A BRAF displacement is a label difference, not a constant. It
    # must still resolve to the same target after the intervening pools
    # have become smaller.
    relative=dict(re.findall(rb'(?m)^(\.L\d+):\n\t\.word (\.L\d+)-\1$',body))
    sites=[]
    def verify(m):
        tag=b'.Lhalf739_%d'%next(ids)
        name=m[1]
        q=now[name]
        p=now[tag]
        value=prior[old[name]:old[name]+2]
        if name in relative:
            dst=relative[name]
            if old[name]+int.from_bytes(value,'big',signed=True)!=old[dst]:
                raise ValueError(('Unexpected SH branch displacement',name))
            value=(now[dst]-q).to_bytes(2,'big',signed=True)
        delta=old[tag]-p
        if ((delta not in (0,2) if padding else delta<0 or delta%4) or data[p]!=0x90+int(m[2])
                or p+4+2*data[p+1]!=q or data[q:q+2]!=value):
            raise ValueError(('Changed SH MOV.W',tag,name))
        if name not in moved:return m[0]
        if int.from_bytes(value,'big')!=moved[name]:
            raise ValueError(('Wrong SH halfword value',name))
        sites.append(name)
        return b'__word739_%d_%s_%s:\n'%(len(sites),m[2],value.hex().encode())+m[0]
    ids=iter(range(body.count(b'\tmov.w\t.L')))
    result=HALF_LOAD.sub(verify,body)
    if set(sites)!=set(moved):raise ValueError('Missing SH MOV.W labels')
    return result,len(sites)


# GCC can encode a distant conditional target with an inverted test
# over BRA/NOP. After compaction the signed 8-bit displacement may fit.
# Preserve an original conditional delay slot exactly. No ordinary
# label or assembler directive may enter or split the discarded pair.
GAP745=rb'(?:'+CALL_META+rb')*'
SKIP745=re.compile(rb'(?m)^\tb(?P<test>[tf])(?P<delayed>\.s)?\t(?P<fall>\.L\d+)\n'+GAP745+
    rb'(?(delayed)(?P<slot>'+FAR_OP+rb'|\tnop\n)'+GAP745+rb')'
    rb'(?P<jump>\tbra\t(?P<to>\.L\d+)\n)'+GAP745+rb'(?P<pad>\tnop\n)'+GAP745+rb'(?P=fall):\n')


def shorten_skips(body,pos,code):
    if b'#APP' in body or CALL_REF.search(body) or re.search(rb'\.L\d+\s*[+-]\s*\d+',body):
        return body,[]
    if b'__skip745_' in body or b'__edge745_' in body:
        raise ValueError('Reserved SH conditional label')
    changes=[]
    labels=set()
    def replace(m):
        fall,to=m['fall'],m['to']
        if fall not in pos or to not in pos or b'.L' in (m['slot'] or b''):return m[0]
        jump=pos[fall]-4
        has=bool(m['delayed'])
        pc=jump-2-2*has
        if pc<0 or delayed(code,pc):return m[0]
        # A delayed PC-relative MOV.W or MOV.L would address data
        # using the branch destination. Leave such pairs untouched.
        if has and code[pc+2]>>4 in (9,13):return m[0]
        # A forward destination also moves back over the removed pair.
        delta=pos[to]-pc-4-4*(pos[to]>=pos[fall])
        if not -256<=delta<=254 or delta%2:return m[0]
        op=(0x89 if m['test']==b't' else 0x8b)+4*has
        old=int.from_bytes(code[jump:jump+2],'big')
        offset=((old&4095)^2048)-2048
        if (code[pc:pc+2]!=bytes((op,1+has)) or old>>12!=10 or
                jump+4+2*offset!=pos[to] or code[jump+2:jump+4]!=NOP):
            raise ValueError('Unexpected SH long conditional')
        slot=code[pc+2:jump]
        changes.append((fall,to,op,slot))
        labels.update((fall,to))
        rec=b'__skip745_%d_%02x_%s_%s_%s:\n'%(len(changes),op,fall[2:],to[2:],slot.hex().encode() or b'x')
        test=b'f' if m['test']==b't' else b't'
        first=b'\tb'+test+(m['delayed'] or b'')+b'\t'+to
        # Keep debug annotations and the original conditional slot.
        return (rec+first+body[m.end('fall'):m.start('jump')]+
                body[m.end('jump'):m.start('pad')]+body[m.end('pad'):m.end()])
    body=SKIP745.sub(replace,body)
    if changes:
        def edge(m):
            if m[1] not in labels:return m[0]
            return b'__edge745_'+m[1][2:]+b':\n'+m[0]
        body=re.sub(rb'(?m)^(\.L\d+):\n',edge,body)
    return body,changes


def check_skips(changes,pos,code):
    for fall,to,op,slot in changes:
        pc=pos[fall]-2-len(slot)
        delta=pos[to]-pc-4
        if (delta%2 or not -256<=delta<=254 or
                code[pc:pos[fall]]!=bytes((op^2,(delta//2)&255))+slot):
            raise ValueError(('Bad SH conditional destination or slot',fall,to))


# Place equal private literals at one address in the intersection of
# their load windows. A BRA and its delay instruction already prevent
# fallthrough. No label or directive may precede the new word there.
BRIDGE746=re.compile(rb'(?m)^\tbra\t(\.L\d+)\n('+FAR_OP+rb'|\tnop\n)'+GAP745+rb'(\.L\d+):\n')


def bridge_words(body,slots,contents,loads,pos,data):
    if b'#APP' in body or CALL_REF.search(body) or re.search(rb'\.L\d+\s*[+-]\s*\d+',body):
        return body,[]
    if b'__gap746_' in body or b'__to746_' in body or b'__load746_' in body:
        raise ValueError('Reserved SH pool label')
    # Each disjoint interval deletes at A, inserts at X, deletes at B.
    # A displacement can grow by at most four bytes, and only across X.
    # Reserve the last four bytes of the PC-relative and short branch
    # ranges, including signed byte dispatch tables and MOVA. Raw data
    # can resemble opcodes: treating it as code here only excludes sites.
    blocked=set()
    def protect(p,q):
        lo,hi=sorted((p,q))
        blocked.update(range((lo//4+1)*4,hi+1,4))
    for i in range(0,len(data)-1,2):
        op,v=data[i],data[i+1]
        if op in (0x89,0x8b,0x8d,0x8f) and 126<=v<=129:
            protect(i,i+4+2*(v-256*(v>=128)))
        elif (op==0xc7 or op>>4==13) and v==255:
            protect(i,(i//4+1+v)*4)
        elif op>>4==9 and v>=254:
            protect(i,i+4+2*v)
    for a,b in re.findall(rb'(?m)^\t\.byte\s+(\.L\d+)-(\.L\d+)$',body):
        protect(pos[a],pos[b])
    holes={}
    for m in BRIDGE746.finditer(body):
        p=pos[m[3]]
        if p<4 or p%4 or p in blocked or delayed(data,p-4) or delayed(data,p):continue
        if b'.L' in m[2] or data[p-2]>>4 in (9,13) or data[p-2]==0xc7:continue
        op=int.from_bytes(data[p-4:p-2],'big')
        if op>>12!=10 or p+2*(((op&4095)^2048)-2048)!=pos[m[1]]:continue
        holes[p]=m
    sites=sorted(holes)
    refs=defaultdict(list)
    for pc,k,r in loads:
        refs[k].append((pos[pc]//4+1)*4)
    last={}
    end=0
    changes=[]
    edits=[]
    targets=set()
    for m in SLOT.finditer(body):
        b,val=m[1],m[2]
        if b not in refs or b in contents or slots.get(b)!=val or val.startswith(b'.LC'):continue
        prev=last.get(val)
        last[val]=m
        if not prev or pos[prev[1]]<end:continue
        a=prev[1]
        low=max(pos[a]+4,refs[b][-1]+8,refs[a][-1]+8)
        high=min(pos[b]-4,refs[b][0]+1020,refs[a][0]+1020)
        i=bisect_left(sites,low)
        if i==len(sites) or sites[i]>high:continue
        x=sites[i]
        gap=holes[x]
        # X also moves back by four when A is removed.
        if pos[b]-pos[a]>2048:continue
        changes.append((a,b,val,gap[1],x))
        targets.add(gap[1])
        record=b'__gap746_%d_%s_%s_%d_%d_%d:\n'%(
            len(changes),gap[1][2:],data[x-2:x].hex().encode(),pos[a],x,pos[b])
        edits.append((*prev.span(),b''))
        edits.append((*m.span(),b''))
        edits.append((gap.start(3),gap.start(3),record+a+b':\n'+m[0]))
        end=pos[b]+4
    if not changes:return body,[]
    out=[]
    prior=0
    for start,stop,text in sorted(edits):
        if start<prior:raise ValueError('Overlapping SH literal merges')
        out.extend((body[prior:start],text))
        prior=stop
    body=b''.join(out)+body[prior:]
    def mark(m):
        if m[1] not in targets:return m[0]
        return b'__to746_'+m[1][2:]+b':\n'+m[0]
    body=re.sub(rb'(?m)^(\.L\d+):\n',mark,body)
    return body,changes


def check_bridges(body,changes,old,prior,now,data):
    if len(prior)-len(data)!=4*len(changes):
        raise ValueError('Unexpected SH literal merge size')
    values={}
    cuts=[]
    inserts=[]
    for i,(a,b,val,target,x) in enumerate(changes,1):
        cuts.extend((old[a],old[b]))
        inserts.append(x)
        if now[a]!=x-4*i:
            raise ValueError('Misplaced SH bridge')
        p=now[a]
        op=int.from_bytes(data[p-4:p-2],'big')
        if (p%4 or now[b]!=p or op>>12!=10 or p+2*(((op&4095)^2048)-2048)!=now[target]
                or data[p-2:p]!=prior[x-2:x]):
            raise ValueError(('Unsafe SH literal bridge',a,b))
        values[a]=values[b]=val
    # Check all previously tagged locations, including every MOV.L,
    # MOV.W, function and jump destination. GAS may not grow a branch.
    for name,p in old.items():
        if name in values:continue
        expected=p-4*bisect_left(cuts,p)+4*bisect_left(inserts,p+1)
        if now[name]!=expected:raise ValueError(('Unexpected SH pool shift',name,p,now[name],expected))
    done=set()
    count=0
    def mark(m):
        nonlocal count
        if m[1] not in values:return m[0]
        done.add(m[1])
        value=values[m[1]]
        if not value.startswith(b'_'):value=b'%08x'%(int(value)&0xffffffff)
        count+=1
        return b'__load746_%d_%s_%s:\n'%(count,m[2],value)+m[0]
    body=USE.sub(mark,body)
    if done!=values.keys():raise ValueError('Missing SH bridge loads')
    print('SH: merged %d literal pairs, saved %d bytes, verified %d loads'%
          (len(changes),4*len(changes),count),file=sys.stderr)
    return body


def share(src, tools, flags, work):
    end = re.search(rb'(?m)^\t\.section\t(?:\.text\.|\.debug_info,)',src)
    if not end:
        raise ValueError('Expected one big-endian SH LTO text section')
    split = end.start()
    body, tail = src[:split], src[split:]
    if re.search(rb'(?m)^\t\.align\s+([3-9]|[1-9]\d+)\b', body):
        raise ValueError('Unsupported alignment')
    # Do not tag loads in any other section.
    if b'.Lpad748_' in body:raise ValueError('Reserved SH pad marker')
    if PAD in body or b'.Laddr731_' in body or b'.Ledge734_' in body:
        raise ValueError('Reserved SH literal or padding marker')
    if b'.Lhalf739_' in body or b'__word739_' in body:
        raise ValueError('Reserved SH halfword label')
    body=epilogues(body)
    runtime={}
    old, uses, code = place(body, tail, tools, flags, work, runtime)
    seen = Counter(LABEL.findall(src))
    refs = defaultdict(list)
    for pc, dest, _ in uses:
        refs[dest].append(old[pc])
    # A second label at the same PC can itself be a direct load
    # target. Never drop its word along with a different label.
    aliases={p for name,p in old.items() if seen[name]>1 and name not in refs}
    aliases.update(p for p,n in Counter(old[name] for name in refs).items() if n>1)
    slots = {m[1]:m[2] for m in SLOT.finditer(body)
             if m[1] in refs and seen[m[1]] == len(refs[m[1]])+1
             and old[m[1]]%4 == 0 and old[m[1]] not in aliases}
    # A label plus an explicit offset could refer to a different word.
    # Such layouts are not emitted by the selected LTO compiler.
    if re.search(rb'\.L[0-9]+\s*[+-]\s*[0-9]+',src):
        slots={}
    # GCC emits a local .set for folded C functions. Keep global,
    # weak, redefined and non-entry names out of the alias table.
    private={m[1]:m[2] for m in FUNCTION.finditer(body) if m[2] in old}
    excluded=set(re.findall(rb'(?m)^\t\.(?:globl|global|weak)\s+([^\n]+)',body))
    sets=re.findall(rb'(?m)^\t\.set\t(_[\w.$]+),(_[\w.$]+)$',body)
    count=Counter(re.findall(rb'(?m)^\t\.set\t(_[\w.$]+),',body))
    aliases={a:b for a,b in sets if b in private and a not in private and count[a]==1
             and a not in excluded and b not in excluded}
    for label,symbol in slots.items():
        if symbol not in aliases: continue
        pc=old[label]
        dest=aliases[symbol]
        if int.from_bytes(code[pc:pc+4],'big')==old[private[dest]]:
            slots[label]=dest
    body,far,helpers=far_calls(body,old,uses,code,slots,runtime)
    shared=sum(dest in RUNTIME for _,dest,_ in helpers.values())
    if far:
        initial=len(code)
        before=len(uses)
        old,uses,code=place(body,tail,tools,flags,work,runtime)
        if len(uses)+len(far)!=before+len(helpers):
            raise ValueError('Unexpected SH call count')
        check_far(far,helpers,old,code,runtime)
        print('SH: verified %d far calls, %d helpers, delta before pool sharing %+d bytes'%
              (len(far),len(helpers),len(code)-initial),file=sys.stderr)
    body,frames=fold_frames(body,old,code)
    if frames:
        n=len(code)
        old,uses,code=place(body,tail,tools,flags,work)
        check_frames(frames,old,code,True)
        size=len({label for label,_ in frames.values()})
        if n-len(code)!=8*len(frames)-16*size:
            raise ValueError('Unexpected SH frame size')
        print('SH: verified %d shared frames, %d islands, saved %d bytes'%
              (len(frames),size,n-len(code)),file=sys.stderr)
    initial=len(code)
    body,calls=short_calls(body,old,uses,code,slots)
    if calls or far:
        body=trim_calls(body,old,True)
        old,uses,code=place(body,tail,tools,flags,work)
        check_calls(calls,old,code)
    body,jumps,skipped=fold_returns(body,old,code)
    # The private literals of far calls are ordinary aligned MOV.L
    # targets. They have one reference each and no address aliases.
    if helpers:
        slots.update((m[1],m[2]) for m in SLOT.finditer(body)
                     if m[1].startswith(b'.Laddr731_'))
    target,redirects=assign_words(slots,uses,old,skipped)
    contents=reuse_words(slots,uses,old,skipped,target,redirects)
    def literal(m):
        name=m[1]
        if name in redirects:return b''
        if name not in contents:return m[0]
        return name+b':\n\t.long\t'+slots[contents[name]]+b'\n'
    if contents:
        print('SH: exchanged %d private literal pairs, saved %d bytes'%
              (len(contents)//2,2*len(contents)),file=sys.stderr)
    pcs=iter(uses)
    def load(m):
        pc,name,_=next(pcs)
        if name!=m[1]: raise ValueError('Unexpected SH load order')
        return m[0].replace(name,target.get(pc,name))
    out=SLOT.sub(literal,USE.sub(load,body))
    now, loads, data = place(out, tail, tools, flags, work, runtime, True)
    if helpers:
        dest={a:target[pc] for pc,a,r in uses if a.startswith(b'.Laddr731_')}
        helpers={key:(dest[a],sym,r) for key,(a,sym,r) in helpers.items()}
    check_far(far,helpers,now,data,runtime)
    if shared:
        print('SH: verified %d static runtime relocations'%shared,file=sys.stderr)
    check_frames(frames,now,data)
    check_returns(jumps,now,data)
    if calls:
        check_calls(calls,now,data)
        print('SH: verified %d direct calls, saved %d instruction and alignment bytes' %
              (len(calls),initial-len(code)),file=sys.stderr)
    removed = sorted(skipped+[old[k] for k in redirects])
    if len(code)-len(data)!=len(removed)*4 or len(uses)!=len(loads):
        raise ValueError('Unexpected text size after address sharing')
    for name, p in old.items():
        if name not in redirects and now[name] != p-4*bisect_left(removed,p):
            raise ValueError(('Unexpected label displacement', name))
    for (pc,a,r),(newpc,b,s) in zip(uses, loads):
        src=contents.get(b,b)
        if newpc!=pc or r!=s or b!=target.get(pc,a) or (a!=src and slots[a]!=slots[src]):
            raise ValueError('Inconsistent address-pool reference')
    print('SH: shared %d address words and constants, saved %d bytes, verified %d loads' %
          (len(redirects), 4*len(redirects),len(loads)), file=sys.stderr)
    if jumps:
        print('SH: verified %d shared returns, saved %d bytes' %
              (len(jumps),4*len(skipped)), file=sys.stderr)
    out,pads=free_pads(out,now,data,seen)
    if pads:
        prior,before=now,data
        now,updated,data=place(out,tail,tools,flags,work,runtime,True)
        if loads!=updated:raise ValueError('SH pad load order changed')
        check_pads(prior,before,now,data,pads)
        check_halves(out,prior,before,now,data,{},padding=True)
        check_far(far,helpers,now,data,runtime)
        check_frames(frames,now,data)
        check_returns(jumps,now,data)
        check_calls(calls,now,data)
        print('SH: moved %d executable NOPs to alignment'%len(pads),file=sys.stderr)
    # The temporary markers must disappear from both the assembly
    # and its map even if no later halfword or conditional is folded.
    def unmark(m):
        now.pop(m[1])
        return b''
    out=re.sub(rb'(?m)^(\.Lpad748_\d+):\n',unmark,out)
    out,moved,saved=move_halves(out,seen,now,data)
    out,shortened=shorten_skips(out,now,data)
    if moved or shortened:
        prior,before=now,data
        now,updated,data=place(out,tail,tools,flags,work,runtime,True)
        if len(before)-len(data)!=saved+4*len(shortened) or loads!=updated:
            raise ValueError('Unexpected SH halfword layout')
        out,n=check_halves(out,prior,before,now,data,moved)
        check_far(far,helpers,now,data,runtime)
        check_frames(frames,now,data)
        check_returns(jumps,now,data)
        check_calls(calls,now,data)
        check_skips(shortened,now,data)
        if shortened:
            print('SH: shortened %d conditionals, saved %d bytes'%
                  (len(shortened),4*len(shortened)),file=sys.stderr)
        print('SH: moved %d halfwords, saved %d bytes, verified %d relocated loads'%
              (len(moved),saved,n),file=sys.stderr)
    out,bridges=bridge_words(out,slots,contents,loads,now,data)
    if bridges:
        prior,before=now,data
        now,updated,data=place(out,tail,tools,flags,work,runtime,True)
        if loads!=updated:raise ValueError('SH bridge load order changed')
        check_halves(out,prior,before,now,data,{})
        check_far(far,helpers,now,data,runtime)
        check_frames(frames,now,data)
        check_returns(jumps,now,data)
        check_calls(calls,now,data)
        check_skips(shortened,now,data)
        out=check_bridges(out,bridges,prior,before,now,data)
    if contents:
        # The final ELF records the original load register and exact
        # constant or symbol for an independent post-link decoder.
        # Local audit symbols add nothing to the raw G1A image.
        if b'__cell744_' in src:raise ValueError('Reserved SH literal witness')
        source=iter(uses)
        records=[]
        def witness_load(m):
            pc,old_name,r=next(source)
            if m[1]!=target.get(pc,old_name) or int(m[2])!=r:
                raise ValueError('SH final literal order changed')
            if m[1] not in contents:return m[0]
            value=slots[old_name]
            if not value.startswith(b'_'):
                value=b'%08x'%(int(value)&0xffffffff)
            records.append(m[1])
            return b'__cell744_%d_%d_%s:\n'%(len(records),r,value)+m[0]
        out=USE.sub(witness_load,out)
        if next(source,None) is not None or set(records)!=contents.keys():
            raise ValueError('Missing SH literal witnesses')
        print('SH: recorded %d exchanged loads'%len(records),file=sys.stderr)
    if not jumps:
        out=re.sub(rb'(?m)^\.Lret722_[0-9]+:\n', b'', out)
    if far or calls:
        # Preserve local, zero-size ELF symbols at exactly the changed
        # BSR sites. The symbols encode the original scratch register,
        # delay word and C target for a separate post-link audit. They
        # are not present in the raw binary or the calculator add-in.
        names={m[2]:m[1] for m in FUNCTION.finditer(body)}
        names.update((sym,sym) for sym in RUNTIME)
        if b'__bsr733_' in out or b'__direct738_' in out:
            raise ValueError('Reserved SH audit label')
        def direct(m):
            dest,slot=calls[m[1]]
            return m[0]+b'\n__direct738_%s_%s_%s:'%(m[2],slot.hex().encode(),names[dest])
        out,n=re.subn(rb'(?m)^(\.Lnear728_(\d+)):',direct,out)
        if n!=len(calls):
            raise ValueError('Missing SH direct-call audit labels')
        def witness(m):
            key,slot=far[m[1]]
            _,dest,r=helpers[key]
            return b'__bsr733_%s_%d_%s_%s:'%(m[2],r,slot.hex().encode(),names[dest])
        out,n=re.subn(rb'(?m)^(\.Lgo731_(\d+)):',witness,out)
        if n!=len(far):
            raise ValueError('Missing SH audit labels')
    return out+tail


def main():
    if Path(sys.argv[0]).name == 'as':
        tools = [r"""@pool_as@""", r"""@CMAKE_NM@""", r"""@CMAKE_OBJCOPY@"""]
        args = sys.argv[1:]
    else:
        tools = sys.argv[1:4]
        args = sys.argv[4:]
    if '-o' not in args or not args[-1].endswith('.s'):
        return subprocess.call([tools[0],*args])
    src = Path(args[-1]).read_bytes()
    if len(src)<1000000 or b'\t.file\t"<artificial>"' not in src[:256]:
        return subprocess.call([tools[0],*args])
    idx = args.index('-o')
    flags = args[:idx]+args[idx+2:-1]
    with tempfile.TemporaryDirectory(prefix='cas-pool-') as work:
        path = Path(work)/'shared.s'
        path.write_bytes(share(src,tools,flags,Path(work)))
        return subprocess.call([tools[0],*args[:-1],path])


if __name__ == '__main__':
    sys.exit(main())
