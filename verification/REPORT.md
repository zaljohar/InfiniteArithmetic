# Verification report

## Five locks
`lake comparator --paranoid`, sandboxed with Bubblewrap, from a copy with no prior build of this
project: accepted (`logs/comparator.txt`). `Challenge.lean` imports only Mathlib.

| Lock | Result |
| --- | --- |
| L1 frozen statements, permitted axioms (`propext`, `Classical.choice`, `Quot.sound`) | Pass |
| L2 leanchecker-paranoid | Pass |
| L3 con-leche, verified mode | Pass |
| L4 con-ron, verified mode | Pass |
| L5 nanoda and lean4lean | Pass |
| Baseline: Lean default kernel; all 25 files at `--trust=0` | Pass |

The same checkers, run directly on an export of the 11 theorems with all their dependencies, also accept.
Limits: Comparator ran as root, which its documentation advises against, and Mathlib came from its
build cache. The proofs used from Mathlib were rechecked by the kernels as part of the export.

## Seven semantic audits
Reviewed by the author of the Lean code, not by an independent person. Items marked M are also
machine-checked in `SemanticAudit.lean`.

| Audit | Result | Evidence |
| --- | --- | --- |
| S1 language and binding | Pass | M: each axiom formula is equivalent to its plain reading, with every variable named |
| S2 axioms | Pass, two notes | M: the same for every IA and ZFC axiom |
| S3 schemas | Pass | M: instances for every formula, with parameters and class quantifiers |
| S4 one model throughout | Pass | M: `=` stays `=`, quantifiers range over all ordinals, `∈` is digit membership in the same structure |
| S5 recursion and arithmetic | Pass | M: the intended model uses Mathlib's ordinal sum and product; 5 = {0, 2} |
| S6 frozen statements, axioms, kernels | Pass | locks above, `frozen.sha256` |
| S7 syntactic bridge | Pass | M: sentences match formulas; `Proves` is sound and complete |

Notes on S2. (1) `v` is a total function on classes, unconstrained off numerals, so Valuation 1 holds
automatically. (2) Sorts are a predicate "is a class" with relativized quantifiers.

## Adversarial tests
`logs/adversarial.txt`: 25 of 25 as expected. Two forged proofs were rejected by all six kernels.
Comparator rejected an altered theorem, an altered ZFC axiom, an altered IA axiom, `sorry`, and a hidden axiom.
nanoda rejected the export when choice was not permitted. The untouched versions were accepted.
`Adversarial.lean`: IA does not prove falsity or the negation of any ZFC axiom, and without Totality
the remaining core axioms no longer give Extensionality.

Two problems were found on the way and fixed: Comparator first refused the solution because a helper
definition was named differently in the two files (definitions now live in one file), and the first
altered-statement tests were void because their exports were empty (the script now stops if that happens).

## Not formalized
- 7.1 mutual interpretability with Kelley–Morse. Lean has the model behind it, not the interpretations.
- 7.2 IA proves Con(ZFC), and ZFC does not interpret IA.
- 7.3 `v` is not definable from the other symbols.
- 6.1 is proved for the standard finite ordinals in every model, not as a single theorem inside IA.

`posted_inconsistent` uses the posted clauses with limits read as "least x ≥ all", over IA's order and class axioms.
`ia_consistent` is relative to Lean's own foundations.
