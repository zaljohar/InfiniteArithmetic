#!/usr/bin/env bash
# Run one stage of the verification and record it:
#   scripts/verify.sh locks|kernels|semantic|adversarial|report [results directory]
# Each stage appends PASS or FAIL lines to results.tsv; `report` turns them into a table
# and fails unless every expected line is present and passed.
set -uo pipefail
cd "$(dirname "$0")/.."
STAGE=${1:?stage}; R=$(realpath -m "${2:-results}"); mkdir -p "$R"; T=$R/results.tsv
export PATH="$(lean --print-prefix)/bin:$PATH"
fail=0
rec(){ if [ "$3" = 0 ]; then v=PASS; else v=FAIL; fail=1; fi; printf '%s\t%s\t%s\n' "$1" "$2" "$v" | tee -a "$T"; }
has(){ grep -qF "$2" "$1"; rec "$3" "$4" $?; }
# Lake replays one harmless notice about Mathlib imports for every dependency of every file,
# which grows to gigabytes. Only that line is dropped; pipefail keeps the command's exit code.
quiet(){ grep -v 'which is designed for use with the module system; consider adding' || true; }
X=$R/work; mkdir -p "$X"
case $STAGE in
locks) # from a clean build of this project; statements, axioms and all kernels
  python3 scripts/check-source.py > "$R/source-scan.txt" 2>&1; rec Statements "Frozen hashes and source scan" $?
  cp Challenge.lean "$X/Challenge.lean"; python3 scripts/make-challenge.py && diff -q Challenge.lean "$X/Challenge.lean" >/dev/null
  rec Statements "Challenge.lean equals the definitions and statements of the development" $?
  rm -rf .lake/build
  lake comparator --paranoid 2>&1 | quiet > "$X/comparator-full.txt"; c=$?
  grep -E '^(Resolving|Building|Build completed|Running|.*kernel accepts|.*kernel rejects|Your solution|error|✖)' "$X/comparator-full.txt" | cut -c1-300 > "$R/comparator.txt"; echo "exit $c" >> "$R/comparator.txt"
  tail -c 20000 "$X/comparator-full.txt" | cut -c1-500 > "$R/comparator-tail.txt"
  cat "$R/comparator.txt"
  [ $c = 0 ] && grep -qF 'Your solution is okay!' "$R/comparator.txt"; rec "Five locks" "L1 exact statements and permitted axioms (Comparator, sandboxed)" $?
  has "$R/comparator.txt" 'Lean paranoid kernel accepts' "Five locks" "L2 leanchecker-paranoid"
  has "$R/comparator.txt" 'con-leche kernel accepts' "Five locks" "L3 con-leche"
  has "$R/comparator.txt" 'con-ron kernel accepts' "Five locks" "L4 con-ron"
  has "$R/comparator.txt" 'nanoda kernel accepts' "Five locks" "L5 nanoda"
  has "$R/comparator.txt" 'lean4lean kernel accepts' "Five locks" "L5 lean4lean"
  has "$R/comparator.txt" 'Lean default kernel accepts' "Five locks" "Baseline: Lean default kernel";;
kernels) # the same kernels directly on an export, then every file at trust level 0
  lake build InfArith Solution 2>&1 | quiet > "$R/build.txt" || { tail -30 "$R/build.txt"; rec Kernels "Build" 1; }
  F=$X/endpoints.ndjson; E=$(sed 's/^/InfArith./' verification/endpoints.txt | tr '\n' ' ')
  lake env leanexport Solution -- $E > "$F"; rec Kernels "Export of the 11 theorems" $?
  sha256sum < "$F" > "$R/export.sha256"
  printf '{"export_file_path":"%s","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true}' "$F" > "$X/nanoda.json"
  k(){ n=$1; shift; timeout 900 "$@" > "$R/kernel-$n.txt" 2>&1; rec Kernels "$n on the export" $?; }
  k leanchecker leanchecker --from-export "$F"
  k leanchecker-paranoid leanchecker-paranoid --from-export "$F"
  k lean4lean lean4lean --import "$F"
  k nanoda nanoda_bin "$X/nanoda.json"
  k con-leche con-leche --verified --jobs=2 "$F"
  k con-ron con-ron --verified --jobs=2 "$F"
  find InfArith InfArith.lean Solution.lean -name '*.lean' | sort | xargs -P2 -I{} sh -c 'lake env lean --trust=0 "{}" >/dev/null 2>&1; echo "exit $? {}"' > "$R/trust-zero.txt"
  [ -s "$R/trust-zero.txt" ] && ! grep -qv '^exit 0 ' "$R/trust-zero.txt"; rec Kernels "Every file at --trust=0" $?
  lake env lean --trust=0 verification/PrintAxioms.lean > "$R/axioms.txt" 2>&1; c=$?
  [ $c = 0 ] && [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$R/axioms.txt")" = "$(grep -c . verification/endpoints.txt)" ]
  rec Kernels "Only the three standard axioms" $?;;
semantic) # S1–S5 and S7 are one Lean file; S6 is the locks
  lake env lean --trust=0 verification/SemanticAudit.lean > "$R/semantic.txt" 2>&1; c=$?; [ $c = 0 ] || head -40 "$R/semantic.txt"
  ! grep -q "sorry" "$R/semantic.txt" || c=1
  A="Seven audits"
  rec "$A" "S1 language and binding" $c
  rec "$A" "S2 axioms of IA and ZFC match their plain readings" $c
  rec "$A" "S3 schemas cover every formula" $c
  rec "$A" "S4 one model throughout" $c
  rec "$A" "S5 recursion and arithmetic" $c
  [ "$(grep -cP '^(Five locks|Statements)\t.*\tPASS$' "$T")" = 9 ]; rec "$A" "S6 frozen statements, axioms, kernels" $?
  rec "$A" "S7 syntactic bridge" $c;;
adversarial)
  lake env lean --trust=0 verification/Adversarial.lean > "$R/adversarial-lean.txt" 2>&1; c=$?; [ $c = 0 ] || head -40 "$R/adversarial-lean.txt"
  rec Adversarial "Controls inside Lean (IA does not prove falsity, Totality is needed, …)" $c
  rm -rf "$X/adv"; mkdir -p "$X/adv"
  scripts/adversarial.sh "$X/adv" > "$R/adversarial.txt" 2>&1; c=$?; cat "$R/adversarial.txt"
  cp -r verification/logs/adversarial "$R/adversarial"
  [ $c = 0 ] && [ "$(grep -c '^OK ' "$R/adversarial.txt")" = 25 ]; rec Adversarial "25 hostile inputs and controls behave as expected" $?;;
report)
  n=$(grep -cP '\tPASS$' "$T" 2>/dev/null); b=$(grep -cP '\tFAIL$' "$T" 2>/dev/null)
  { echo "# Verification results"; echo
    if [ "$n" = 27 ] && [ "$b" = 0 ]; then echo "**All 27 checks passed.**"; else echo "**NOT VERIFIED: $n of 27 checks passed, ${b:-0} failed.**"; fi
    echo; echo "Commit \`${GITHUB_SHA:-$(git rev-parse HEAD 2>/dev/null)}\`, Lean $(lean --version | grep -oP "version \K[^,]+")"; echo
    echo "| Group | Check | Result |"; echo "| --- | --- | --- |"; awk -F'\t' '{print "| "$1" | "$2" | "$3" |"}' "$T"; echo
    echo "The audits listed as S1–S5 and S7 are the machine-checked part, in \`verification/SemanticAudit.lean\`. Whether the plain readings there express the intended meaning is a human judgement; see \`verification/REPORT.md\`, which also lists what is not formalized."
  } | tee "$R/SUMMARY.md"
  [ "$n" = 27 ] && [ "$b" = 0 ] || fail=1
  size=$(du -sm --exclude=work "$R" | cut -f1); [ "$size" -le 20 ] || { echo "results are ${size} MB; expected a few logs"; fail=1; };;
*) echo "unknown stage $STAGE"; exit 2;;
esac
exit $fail
