#!/usr/bin/env python3
"""Frozen hashes, forbidden tokens and imports. Not a proof checker."""
import hashlib,re,sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
for l in (root/'verification/frozen.sha256').read_text().split('\n'):
    if l:
        h,n=l.split(None,1)
        if hashlib.sha256((root/n).read_bytes()).hexdigest()!=h: sys.exit(f'FROZEN MISMATCH: {n}')
print('Frozen hashes match.')
def strip(s):
    out=[];i=d=0
    while i<len(s):
        if s.startswith('/-',i): d+=1;i+=2
        elif d and s.startswith('-/',i): d-=1;i+=2
        elif d: i+=1
        elif s.startswith('--',i): i=(s.find('\n',i)+1 or len(s)+1)-1
        else: out.append(s[i]);i+=1
    return ''.join(out)
fs=sorted((root/'InfArith').rglob('*.lean'))+[root/'InfArith.lean',root/'Solution.lean']
for p in fs:
    s=strip(p.read_text())
    if m:=re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|debug\.\S*)\b',s): sys.exit(f'Forbidden token {m[0]} in {p.name}')
    if re.search(r'^\s*import\s+Challenge\b',s,re.M): sys.exit(f'Challenge imported: {p.name}')
if re.search(r'^import (?!Mathlib)',(root/'Challenge.lean').read_text(),re.M): sys.exit('Challenge imports the development')
print(f'Source scan: no forbidden tokens in {len(fs)} files; Challenge imports only Mathlib.')
