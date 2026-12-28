#!/usr/bin/env bash
# Hostile inputs. Every line must print OK: the control accepted, every attack rejected.
cd "$(dirname "$0")/.."; ROOT=$PWD
W=${1:?work directory}; mkdir -p $W/m; L=$ROOT/verification/logs/adversarial; mkdir -p $L
E=$(sed 's/^/InfArith./' verification/endpoints.txt | tr '\n' ' ')
# the constants Comparator itself exports besides the endpoints
B='Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'
E="$E $B"
[ -f $W/sol.nd ] || lake env leanexport Solution -- $E > $W/sol.nd
python3 - $W <<'P'
import sys,json
W=sys.argv[1]
c=open('Challenge.lean').read()
def sub(a,b):
    assert c.count(a)==1,(a,c.count(a)); return c.replace(a,b)
open(W+'/m/M0.lean','w').write(c)                                    # control
open(W+'/m/M1.lean','w').write(sub('Proves (Th IA) φ.interp.sentence','Proves (Th Base) φ.interp.sentence'))   # altered theorem
open(W+'/m/M2.lean','w').write(sub('(.all (.imp (.mem 0 1) (.mem 0 3)))','(.all (.imp (.mem 0 3) (.mem 0 1)))'))  # Power Set altered
open(W+'/m/M3.lean','w').write(sub('def valuation3','def valuation3 : Fm := .bot\ndef valuation3Old'))          # axiom altered
cheat=c.replace('namespace InfArith\nuniverse u\nopen Ground\n','namespace InfArith\nuniverse u\nopen Ground\naxiom cheat : False\n')
i=cheat.index('axiom cheat')
open(W+'/m/M4.lean','w').write(cheat[:i]+cheat[i:].replace('  sorry','  exact cheat.elim'))                         # hidden axiom
# corrupted proof objects
lines=open(W+'/sol.nd').read().split('\n')
names={0:''};thm={};nat0=None
for k,l in enumerate(lines):
    if not l: continue
    d=json.loads(l)
    if 'in' in d:
        if 'str' in d: names[d['in']]=(names[d['str']['pre']]+'.'+d['str']['str']).lstrip('.')
        elif 'num' in d: names[d['in']]=names[d['num']['pre']]+'.%s'%list(d['num'].values())[-1]
    elif 'thm' in d: thm[names[d['thm']['name']]]=(k,d)
    elif d.get('natVal')=='0': nat0=d['ie']
def corrupt(out,val):
    k,d=thm['InfArith.ia_proves_zfc']; d=json.loads(json.dumps(d)); d['thm']['value']=val
    l=list(lines); l[k]=json.dumps(d,separators=(',',':')); open(out,'w').write('\n'.join(l))
corrupt(W+'/c1.nd',nat0)                                             # proof := 0
corrupt(W+'/c2.nd',thm['InfArith.ia_consistent'][1]['thm']['value'] if thm['InfArith.ia_consistent'][0]<thm['InfArith.ia_proves_zfc'][0] else thm['InfArith.core_proves_zfc'][1]['thm']['value'])  # a valid proof of another theorem
for t in('sol','c1','c2','noax'):
    ax=["propext","Quot.sound"]+([] if t=='noax' else ["Classical.choice"])
    json.dump({"export_file_path":W+'/'+('sol' if t=='noax' else t)+'.nd',"permitted_axioms":ax,"unpermitted_axiom_hard_error":True,"nat_extension":True,"string_extension":True,"print_success_message":True},open(W+f'/{t}.json','w'))
P
for m in 0 1 2 3 4; do ( lake env lean --root=$W/m -o $W/m/M$m.olean $W/m/M$m.lean >$W/m/M$m.log 2>&1
  LEAN_PATH=$(lake env printenv LEAN_PATH):$W/m leanexport M$m -- $E > $W/m$m.nd 2>>$W/m/M$m.log ) & [ $((m%3)) = 2 ] && wait; done; wait
for m in 0 1 2 3 4; do [ -s $W/m$m.nd ] || { echo "BROKEN TEST: mutant $m was not exported"; exit 1; }; done
BAD=$W/unexpected; rm -f "$BAD"
# A rejection counts only if the checker ran and objected: 1, or 101 for nanoda's Rust panic.
# Timeouts (124), missing tools (127), crashes and signals are failures of the test.
say(){ want=$1; name=$2; code=$3; r=UNEXPECTED
  case $want-$code in accept-0|reject-1|reject-101) r=OK;; *) touch "$BAD";; esac
  printf '%-11s %-7s exit %-3s %s\n' $r $want $code "$name"; }
# Comparator must also give the expected reason.
cmp(){ timeout 600 lake comparator --challenge-from-export=$W/$2.nd --solution-from-export=$W/$3.nd > $L/$4.txt 2>&1; c=$?
  grep -qF "$5" $L/$4.txt || c="$c-wrong-reason"; say $1 "Comparator: $4" $c; }
( cmp accept m0 sol control 'Your solution is okay!'; cmp reject m1 sol altered-theorem "statement do not match: 'InfArith.ia_proves_zfc'" ) &
( cmp reject m2 sol altered-ZFC-axiom "'InfArith.ZF.powerSet'"; cmp reject m3 sol altered-IA-axiom "'InfArith.Ax.valuation3'" ) &
wait
cmp reject m0 m0 sorry-as-solution "Illegal axiom detected: 'sorryAx'"
cmp reject m0 m4 hidden-axiom "Illegal axiom detected: 'InfArith.cheat'"
chk(){ w=$1; t=$2; for c in leanchecker leanchecker-paranoid lean4lean nanoda con-leche con-ron; do
  case $c in leanchecker*) a="$c --from-export $W/$t.nd";; lean4lean) a="lean4lean --import $W/$t.nd";; nanoda) a="nanoda_bin $W/$t.json";; *) a="$c --verified --jobs=2 $W/$t.nd";; esac
  timeout 600 $a > $L/$t-$c.txt 2>&1; say $w "$c: $3" $?; done; }
chk accept sol 'untouched export' &
chk reject c1 'proof of ia_proves_zfc replaced by 0' &
chk reject c2 'proof of ia_proves_zfc replaced by another proof' &
wait
timeout 600 nanoda_bin $W/noax.json > $L/noax.txt 2>&1; say reject 'nanoda: Classical.choice not permitted' $?
[ ! -e "$BAD" ]
