# Infinite arithmetic interprets ZFC, in Lean

[![Verify](https://github.com/zaljohar/InfiniteArithmetic/actions/workflows/verify.yml/badge.svg)](https://github.com/zaljohar/InfiniteArithmetic/actions/workflows/verify.yml)

The paper is *Infinite arithmetic interprets ZFC*: [read it here](paper/paper.md) or [download the PDF](paper/paper.pdf).
These are copies made on 28 December 2026 of the [online version](https://claude.ai/artifact/VQofFNht6TvsN7PDh84R1Z).

Lean 4.37.1, Mathlib v4.37.1. Start with `InfArith/Definitions.lean` (every definition) and
`InfArith/Results.lean` (every result). `Proves` is derivability in a finitary calculus, not truth.

| Theorem | Content |
| --- | --- |
| `ia_proves_zfc`, `core_proves_zfc` | IA proves each ZFC axiom under digit membership; `core` omits Valuation 2, Valuation 4 and Successor Cardinals |
| `core_interprets_zfc` | every theorem of ZFC translates to a theorem of the core axioms |
| `zfc_consistent_of_core` | if the core axioms are consistent, so is ZFC |
| `ia_consistent` | IA is consistent (has a model in Lean) |
| `core_proves_valuation2`, `core_proves_successorCardinals` | axioms 16 and 19 are redundant |
| `pairing_total_injective` | the pairing function is defined everywhere and one-to-one |
| `ackermann_agreement` | on 0, 1, 2, …, membership is Ackermann's |
| `posted_inconsistent` | the posted commutative arithmetic is inconsistent |
| `plain_pair_collision` | with the plain least limit, ⟨0,1⟩ = ⟨ω,0⟩ |

Build: `lake exe cache get && lake build`. Locks: `lake comparator --paranoid`.
Report: `verification/REPORT.md`.

Every push to `main` runs all the checks on GitHub: the five locks, the kernels, the seven audits and the
adversarial tests. Each run shows a table of results and keeps the logs as the artifact `verification-results`.
To run them yourself: `for s in locks kernels semantic adversarial report; do scripts/verify.sh $s; done`.

**Disclosure.** Claude, Anthropic's AI model, wrote this Lean code and drafted the paper. It also worked out
the corrections and proofs. The original system and its membership relation are from the MathOverflow question
[Can Set Theory be turned into Infinite Arithmetic?](https://mathoverflow.net/questions/456029/can-set-theory-be-turned-into-infinite-arithmetic)

`InfArith/Calculus` is adapted from the author's MAC-NF repository.
