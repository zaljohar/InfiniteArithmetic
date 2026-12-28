#!/usr/bin/env python3
"""Write Challenge.lean: InfArith/Definitions.lean word for word, then the
endpoint statements of InfArith/Results.lean with `sorry`. It imports only
Mathlib, so Comparator checks the development against an independent file."""
import re
KEY=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private )*(def|abbrev|inductive|structure|theorem|instance|class|namespace|section|end|open|variable|local|universe|include|omit|macro_rules|syntax|elab|partial|import|set_option)\b\s*(\S*)')
def blocks(src):
    out=[];cur=[];pend=[]
    lines=src.split('\n');i=0;opened=False
    while i<len(lines):
        l=lines[i]
        if l.startswith('/-'):
            opn=bool(cur) and cur[-1].strip().endswith(' in')
            if cur and not opn: out.append(cur);cur=[]
            c=[l]
            while '-/' not in lines[i]:
                i+=1;c.append(lines[i])
            if opn: cur+=c;opened=True
            else: pend=c if l.startswith('/--') else []
        elif KEY.match(l):
            if opened or (cur and cur[-1].strip().endswith(' in')): cur.append(l);opened=False
            else:
                if cur: out.append(cur)
                cur=pend+[l]; pend=[]
        elif l.strip() and not l.startswith('--'):
            if cur: cur.append(l)
        i+=1
    if cur: out.append(cur)
    return out
def head(b):
    k=0
    while True:
        if b[k].startswith('/--'):
            while '-/' not in b[k]: k+=1
            k+=1
        elif b[k].strip().endswith(' in'): k+=1
        else: break
    m=KEY.match(b[k]); return m.group(1),m.group(2)
defs=open('InfArith/Definitions.lean').read().rstrip()
ENDS=[l.strip() for l in open('verification/endpoints.txt') if l.strip()]
res=open('InfArith/Results.lean').read()
st=[]
for b in blocks(res):
    k,n=head(b)
    if k=='theorem' and n in ENDS:
        t='\n'.join(b)
        t=t[:t.index(' :=',)] if not re.search(r'\(S := S\)',t[:t.index(' :=')]) else t
        st.append(t+' := by\n  sorry')
open('Challenge.lean','w').write(defs+'\n\n/-! ## The endpoints -/\nnamespace InfArith\nuniverse u\nopen Ground\n'+'\n'.join(st)+'\nend InfArith\n')
assert len(st)==len(ENDS),(len(st),ENDS)
