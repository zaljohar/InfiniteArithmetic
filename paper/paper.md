# Infinite arithmetic interprets ZFC

Dec 28, 2026 · Zuhair Al-Johar

## Summary

Ackermann’s coding of finite sets by natural numbers [\[3\]](https://doi.org/10.1007/BF01594179) [\[4\]](https://doi.org/10.1305/ndjfl/1193667707) extends to the infinite: if every ordinal has a transfinite binary expansion, then “the y-th binary digit of x is 1” is a membership relation that satisfies all of ZFC.

**Main Theorem.** Let IA be the theory of ordinals, classes of ordinals and binary values set out in section 1. Define y ∈ x to mean that the numeral with value x has digit 1 at position y. Then IA proves every axiom of ZFC, with quantifiers ranging over all ordinals and equality read as equality.

Three further results are proved:

- On finite numbers, ∈ is exactly Ackermann’s membership (section 6).
- IA is mutually interpretable with Kelley–Morse class theory with global choice, so it is stronger than ZFC (section 7).
- The value function v cannot be defined from the other symbols, assuming an inaccessible cardinal is consistent (section 7).

The system is a corrected form of one proposed on MathOverflow in [Can Set Theory be turned into Infinite Arithmetic?](https://mathoverflow.net/questions/456029/can-set-theory-be-turned-into-infinite-arithmetic) [\[1\]](https://mathoverflow.net/questions/456029/can-set-theory-be-turned-into-infinite-arithmetic), which followed an earlier version [\[2\]](https://mathoverflow.net/questions/455265/can-set-theory-be-interpreted-in-infinite-arithmetic). Section 8 explains the corrections. The Main Theorem, the redundancy of axioms 16 and 19, the consistency of IA (relative to Lean’s foundations), and the two failures shown in section 8 have been [verified in Lean 4](https://github.com/zaljohar/InfiniteArithmetic). Result 6.1 has been verified for the standard finite numbers in every model. The formal proofs [\[15\]](https://github.com/zaljohar/InfiniteArithmetic) are written in Lean 4 [\[16\]](https://doi.org/10.1007/978-3-030-79876-5_37) with the library Mathlib [\[17\]](https://doi.org/10.1145/3372885.3373824) and a proof calculus adapted from [\[18\]](https://github.com/zaljohar/MAC-NF). They were checked with Comparator [\[19\]](https://github.com/leanprover/comparator), Lean’s own kernel, and the checkers lean4lean [\[20\]](https://arxiv.org/abs/2403.14064), nanoda [\[21\]](https://github.com/ammkrn/nanoda_lib), con-leche [\[22\]](https://github.com/leanprover/con-leche) and con-ron [\[23\]](https://github.com/leanprover/con-ron). The proofs in section 7 were written by Claude and have not been formalized. The paper has not been refereed.

**Disclosure.** This paper was drafted by Claude, Anthropic’s AI model. Claude also worked out the corrections and proofs, and wrote the Lean code. The original system and its membership relation are from the MathOverflow question.

## 1. The system IA

IA is a two-sorted first-order theory with equality. In every schema, formulas may use all the symbols, quantifiers over classes, and parameters.

### Symbols

| Symbol | What it is meant to capture |
| --- | --- |
| a, b, x, y, … | Ordinal numbers, finite and infinite |
| A, B, X, 𝔄, … | Classes: arbitrary collections of ordinals |
| x < y | x comes before y |
| x + y, x × y | Ordinal sum and product |
| x ε X | The ordinal x belongs to the class X |
| v𝔄 | The ordinal whose transfinite binary expansion is the numeral 𝔄 |

The symbol ε only speaks about collections of ordinals. The membership ∈ of set theory is defined below.

### Order

| No. | Axiom | Statement | Intent |
| --- | --- | --- | --- |
| 1 | Sorts | x ≠ X | Ordinals and classes are different things |
| 2 | Irreflexive | not x < x | Nothing precedes itself |
| 3 | Transitive | x < y and y < z imply x < z | Precedence carries along |
| 4 | Connected | x ≠ y implies x < y or y < x | Ordinals form a line |
| 5 | Well-Founded | If φ holds of some ordinal, there is a least ordinal of which φ holds | Transfinite induction |
| 6 | No Largest | For every x there is y with x < y | Numbers never run out |
| 7 | Infinity | A limit exists | There is a number beyond all finite ones |
| 8 | Replacement | If a formula φ is one-one from {x : ψ(x)} into the ordinals below some l, then there is k with x < k whenever ψ(x) | A collection no larger than an initial segment is bounded |

Here 0 is the least ordinal and S(x) is the least ordinal above x. A **limit** is an l ≠ 0 such that for every r < l there is s with r < s < l. The least limit is ω.

### Arithmetic

For a limit λ, the limit of f(α) over α < λ means the least x with x ≥ f(α) for all α < λ.

| No. | Axiom | Statement | Intent |
| --- | --- | --- | --- |
| 9 | Addition | a + 0 = a; a + S(b) = S(a + b); a + λ is the limit of a + α over α < λ | Count on b steps after a |
| 10 | Multiplication | a × 0 = 0; a × S(b) = (a × b) + a; a × λ is the limit of a × α over α < λ | Add a to itself b times |

### Classes

| No. | Axiom | Statement | Intent |
| --- | --- | --- | --- |
| 11 | Extensionality | Classes with the same members are equal | A class is determined by its members |
| 12 | Comprehension | There is X whose members are exactly the y with φ(y), for each φ in which X is not free | Every describable collection is a class |

### Pairs and numerals (definitions)

**Pair.** ⟨a, b⟩ = ((l × l) × b) + (l × a), where l is the least limit above a and b that is closed under ×, meaning x × y < l for all x, y < l. It codes two ordinals as one, so that classes can represent functions.

**Numeral.** A class 𝔄 is a numeral of length l if it is a function from the ordinals below l to {0, 1}, given as pairs ⟨y, 0⟩ and ⟨y, 1⟩, and l is the least ordinal above every y with ⟨y, 1⟩ ε 𝔄. It is a transfinite string of bits, ⟨y, 1⟩ meaning “digit y is 1”. The condition on l forbids a tail of zeros, as ordinary notation forbids leading zeros.

### Values

| No. | Axiom | Statement, for numerals 𝔄 and 𝔅 | Intent |
| --- | --- | --- | --- |
| 13 | Valuation 1 | v𝔄 exists | Every bit string denotes a number |
| 14 | Uniqueness | v𝔄 = v𝔅 implies 𝔄 = 𝔅 | Different strings denote different numbers |
| 15 | Totality | Every ordinal is v𝔄 for some 𝔄 | Every number has a binary expansion |
| 16 | Valuation 2 | ⟨y, 1⟩ ε 𝔄 implies y < v𝔄 | As y < 2^y for finite y |
| 17 | Valuation 3 | If 𝔄 is shorter than 𝔅, then v𝔄 < v𝔅 | More digits make a larger number |
| 18 | Valuation 4 (optional) | If 𝔄 and 𝔅 have the same finite length and differ, the one with 1 at the highest differing position has the larger value | v is the ordinary binary value on finite strings |

### Membership (definition)

**y ∈ x** means: there is a numeral 𝔄 with v𝔄 = x and ⟨y, 1⟩ ε 𝔄. In words, the y-th binary digit of x is 1. Every ordinal is thereby a set.

### Cardinals

Card(x) means that for every y < x, no class is a one-one function from the ordinals below x into the ordinals below y.

| No. | Axiom | Statement | Intent |
| --- | --- | --- | --- |
| 19 | Successor Cardinals | For every x there is y > x with Card(y) | Sizes never run out |

Axioms 16 and 19 follow from the others (section 6). They are listed because they state part of the intended picture.

## 2. Order and arithmetic

The usual facts about ordinals and their arithmetic, as in [\[5\]](https://doi.org/10.1007/3-540-44761-X), hold in IA. “Below l” means “among the ordinals x < l”. A collection is **bounded** if it lies below some ordinal. By axioms 2–6, nonempty definable collections have unique least elements, transfinite induction holds, S(x) always exists, and x < y implies S(x) ≤ y.

**2.1.** Every ordinal is 0, a successor, or a limit.

*Proof.* If x ≠ 0 is not a limit, some r < x has nothing strictly between r and x, so x = S(r). ∎

**2.2.** If φ(0) holds, and φ(n) implies φ(S(n)) for n < ω, then φ(n) holds for all n < ω. Also n < ω implies S(n) < ω.

*Proof.* The second claim holds because ω is a limit. A least counterexample to the first is neither 0 nor a limit, so it is S(m) with φ(m) true, a contradiction. ∎

**2.3.** Let f be a strictly increasing definable function defined on all ordinals, or on those below some k. Then f(x) ≥ x.

*Proof.* Let x be least with f(x) < x. Then f(f(x)) < f(x), so f(x) is a smaller counterexample. ∎

**2.4.** If b < c, then a + b < a + c.

*Proof.* By induction on c. If c = S(d), then b ≤ d and a + b ≤ a + d < S(a + d) = a + c. If c is a limit, then S(b) < c and a + b < a + S(b) ≤ a + c. ∎

Hence a ≤ a + b, and b ≤ a + b by 2.3. By induction 0 + a = a, so a × 1 = 0 + a = a.

**2.5 (Subtraction).** If a ≤ c, there is exactly one d with a + d = c.

*Proof.* Since a + S(c) ≥ S(c) > c, let e be least with a + e > c. Then e ≠ 0. If e were a limit, a + b ≤ c for all b < e would give a + e ≤ c. So e = S(d), and a + d ≤ c < S(a + d) gives a + d = c. Uniqueness is 2.4. ∎

**2.6.** If a > 0 and b < c, then a × b < a × c.

*Proof.* By induction on c. If c = S(d), then a × b ≤ a × d < (a × d) + a = a × c. If c is a limit, then a × b < a × S(b) ≤ a × c. ∎

Hence b ≤ a × b when a > 0, and a = a × 1 ≤ a × b when b > 0.

**2.7.** If x ≤ x′ and y ≤ y′, then x + y ≤ x′ + y′ and x × y ≤ x′ × y′.

*Proof.* Monotonicity on the left follows by induction on y from the clauses and 2.4. Monotonicity on the right is 2.4 and 2.6. ∎

**2.8 (Division).** If a > 0, every c equals (a × b) + r for exactly one pair b, r with r < a.

*Proof.* Since a × S(c) ≥ S(c) > c, let b be least with a × S(b) > c. Then a × b ≤ c: this is clear if b = 0 and holds by minimality if b is a successor. If b is a limit, then a × β ≤ a × S(β) ≤ c for each β < b by minimality, so a × b ≤ c. By 2.5, c = (a × b) + r. Since c < (a × b) + a, 2.4 gives r < a.

For uniqueness, if b < b′ then (a × b) + r < a × S(b) ≤ a × b′ ≤ (a × b′) + r′. If b = b′, use 2.5. ∎

**2.9.** For every c, c + ω is a limit greater than c, and c + ω ≥ ω.

*Proof.* If r < c + ω, then r < c + n for some n < ω, and c + n < c + ω. The rest is 2.4 and the remark after it. ∎

## 3. Iteration

Definable operations can be iterated ω times without leaving the bounded classes. This is where Replacement does its first work. For n < ω, write **code(x, n) = (ω × x) + n**. By 2.8 it determines x and n.

**3.1 (Iteration Lemma).** Let G be a definable function on ordinals with G(x) > x for all x, and let c be an ordinal. There are ordinals x(n) for n < ω, definable from n, with x(0) = c and x(S(n)) = G(x(n)), and N = {x(n) : n < ω} is a bounded class.

*Proof.* Call a class F an n-run if three conditions hold:

1. Its members are codes code(z, m) with m ≤ n, with exactly one z for each m ≤ n.
2. code(c, 0) ε F.
3. If m < n and code(z, m) ε F, then code(G(z), S(m)) ε F.

By 2.2 there is exactly one n-run for each n < ω. For existence, extend an n-run by code(G(z), S(n)), where code(z, n) is its last member. For uniqueness, compare two runs by induction on m ≤ n. Let x(n) be the z with code(z, n) in the n-run.

Then x(S(n)) = G(x(n)) > x(n), so the x(n) are strictly increasing. The relation “x = x(n)” is therefore one-one from N into the ordinals below ω. By Replacement, N is bounded; it is a class by Comprehension. ∎

## 4. Pairing and numerals

Pairing is one-to-one, so numerals are the same thing as bounded classes of ordinals, and v matches those with the ordinals.

**4.1.** For all a, b there is a limit l above both that is closed under ×. So ⟨a, b⟩ is always defined.

*Proof.* Let c be the larger of a and b, plus ω. Let G(x) = x × x for x ≥ ω and G(x) = S(x) for x < ω. If x ≥ ω, then x = x × 1 < x × x, so G(x) > x always. Apply 3.1, and let l be the least ordinal above all of N.

Since N has no largest element, l is a limit, and l > c, which is above a and b. If x, y < l, then x, y ≤ x(n) for some n, so x × y ≤ x(n) × x(n) = x(S(n)) < l. ∎

**4.2.** If ⟨a, b⟩ = ⟨a′, b′⟩, then a = a′ and b = b′.

*Proof.* Let l and l′ be the limits used for the two pairs.

Suppose l = l′. Since l × a < l × l, division by l × l gives b = b′ and l × a = l × a′. Then a = a′ by 2.6.

Suppose l < l′. Then ⟨a, b⟩ < ((l × l) × b) + (l × l) = (l × l) × S(b) < (l × l) × l < l′. The last step holds because l < l′ and l′ is closed under ×. Since l′ is the least suitable limit for a′ and b′, the smaller l is not suitable, so a′ ≥ l or b′ ≥ l. That one is nonzero, so ⟨a′, b′⟩ ≥ l′, and the two values differ. The case l′ < l is symmetric. ∎

For a bounded class A, let len(A) be the least ordinal above all its members. Let χ(A) be the class of all ⟨y, 1⟩ with y ε A, together with all ⟨y, 0⟩ with y < len(A) and y not in A.

**4.3.** The map from A to χ(A) is a bijection from bounded classes to numerals, and χ(A) has length len(A).

*Proof.* By 4.2, χ(A) is a function from the ordinals below len(A) to {0, 1}. Since len(A) is the least ordinal above its 1-positions, it is a numeral. A is recovered as the class of y with ⟨y, 1⟩ ε χ(A). Conversely, given a numeral 𝔄, let A be its class of 1-positions. The length of 𝔄 is len(A) by definition, so 𝔄 = χ(A) by Extensionality. ∎

Write **#A = v(χ(A))**. By axioms 13–15, # is a bijection from the bounded classes onto all ordinals. For an ordinal x, let **E(x)** be the bounded class with #E(x) = x. By the definition of ∈, **y ∈ x if and only if y ε E(x)**.

**4.4.** If y ∈ x, then y < x. This is axiom 16.

**4.5.** If len(E(x)) < len(E(y)), then x < y. This is axiom 17.

**4.6 (Set existence).** If the collection of y with φ(y) is bounded, there is exactly one ordinal x such that, for all y, y ∈ x if and only if φ(y).

*Proof.* By Comprehension the collection is a class A. Take x = #A. If x′ has the same elements, then E(x′) = A by Extensionality, so x′ = #A. ∎

## 5. Proof of the Main Theorem

Each ZFC axiom reduces to showing that some collection of ordinals is bounded; 4.6 then supplies the set. Below, x ⊆ y means that every element of x is an element of y.

1. **Extensionality.** This is the uniqueness part of 4.6.
2. **Foundation.** Let x be nonempty and let m be its least element in the order <. If z ∈ m, then z < m by 4.4, so z is not in x.
3. **Pairing.** The collection {a, b} is bounded.
4. **Union.** If y ∈ z and z ∈ x, then y < z < x by 4.4. So the union is bounded by x.
5. **Separation.** The y ∈ x with φ(y) are bounded by x.
6. **Power Set.** Let k = len(E(x)). If y ⊆ x, then len(E(y)) ≤ k < S(k) = len({k}), so y < #{k} by 4.5. So the subsets of x are bounded.
7. **Infinity.** Let G(y) be the ordinal whose elements are y and the elements of y. It exists by 4.6, and G(y) > y by 4.4. Apply 3.1 with c = #∅. The class N is bounded, contains the empty set, and is closed under G. So #N is an inductive set.
8. **Replacement.** Let φ(u, w) be functional for u ∈ x, and let I be its image. Send each w in I to the least u ∈ x with φ(u, w). If w and w′ go to the same u, then w = w′ because φ is functional. So this is one-one from I into the ordinals below x, and I is bounded by axiom 8.
9. **Choice.** Let x be a set of nonempty, pairwise disjoint sets. Let C collect the least element, in the order <, of each member of x. If m ∈ z and z ∈ x, then m < x, so C is bounded. If the least element of a member z′ lies in z, then z = z′ by disjointness. So C meets each member of x in exactly one point.

This proves the Main Theorem. ∎

## 6. Ackermann’s coding and the redundant axioms

With Valuation 4, the defined membership restricts to Ackermann’s [\[3\]](https://doi.org/10.1007/BF01594179) on the finite numbers. Axioms 16 and 19 are consequences of the rest.

**6.1.** Assume Valuation 4. For every numeral 𝔄 of finite length, v𝔄 is its ordinary binary value. So for finite x, y ∈ x if and only if 2^y occurs in the binary expansion of x.

*Proof.* For n < ω, let bin(n) be its binary expansion. This lists exactly the numerals of finite length. Numerical order compares length first, then the highest differing digit. So by axioms 17 and 18, the map from n to v(bin(n)) is strictly increasing. By axioms 15 and 17, its values form an initial segment of the ordinals. A strictly increasing map from the ordinals below ω onto an initial segment is the identity, by induction. ∎

**6.2.** Valuation 2 follows from the other axioms.

*Proof.* Let f(l) be the value of the numeral χ(A), where A is the class of all ordinals below l, so that every digit is 1. This numeral has length l. By axiom 17, f is strictly increasing, so f(l) ≥ l by 2.3. If digit y of 𝔄 is 1, then 𝔄 is longer than y, so v𝔄 > f(y) ≥ y. ∎

**6.3.** Successor Cardinals follows from the other axioms.

*Proof.* The argument adapts Hartogs’s [\[6\]](https://doi.org/10.1007/BF01458215). Fix x. Consider the ordinals y for which some class f maps the ordinals below y one-one into those below x. For such f, let R(f) be the class of all ⟨f(a), f(b)⟩ with a ≤ b < y.

R(f) determines y. Suppose R(f) = R(g), where g is defined on the ordinals below y′. Then f and g have the same range, and f followed by the inverse of g is an order isomorphism from the ordinals below y to those below y′. By 2.3 in both directions, y = y′.

The codes #R(f) are bounded. Take a limit l > x closed under ×. For a, b < x, the limit l′ used for ⟨a, b⟩ satisfies l′ ≤ l, so ⟨a, b⟩ < (l′ × l′) × l′ ≤ (l × l) × l. Call this last ordinal p. Then len(R(f)) ≤ p, so #R(f) < #{p}.

Sending y to its least such code is therefore one-one with bounded values. By Replacement, these y are bounded. Let k be the least ordinal that is not among them. Every y ≤ x is among them, so k > x. If y < k, then y maps one-one into x, so k cannot map one-one into y, or it would map into x. Hence Card(k). ∎

## 7. Strength and consistency

IA has exactly the strength of Kelley–Morse class theory [\[7\]](https://search.worldcat.org/oclc/1365153) [\[8\]](https://ci.nii.ac.jp/ncid/BA07858494) with global choice (KM). Interpretations between theories are understood as in [\[9\]](https://catalog.hathitrust.org/Record/004484614).

**7.1.** IA, with or without Valuation 4, and KM are mutually interpretable. So IA is consistent if and only if KM is.

*IA interprets KM.* The sets are the ordinals under ∈ and the classes are IA’s classes, with x identified with E(x). The set axioms are section 5. Class Extensionality and full Comprehension are axioms 11 and 12. Class Replacement is item 8 of section 5, where φ may contain classes. Foundation for classes follows by taking least elements, and < is a global well-order.

*KM interprets IA.* Ordinals are ordinals, classes are classes of ordinals, and + and × are given by the usual recursions. Axioms 1–12 are then standard theorems [\[5\]](https://doi.org/10.1007/3-540-44761-X). By 4.2 and 4.3, numerals correspond to bounded sets of ordinals. Order these sets by three rules:

1. Shorter length comes first.
2. For equal finite length, the set containing the highest differing position comes later.
3. For equal infinite length, use a fixed global well-order.

By Power Set, the bounded sets of length at most l form a set. So this is a well-order in which each element has only a set of predecessors. There are unboundedly many lengths, so its order type is that of all the ordinals. Let v𝔄 be the position of the corresponding set. Axioms 13–15 hold because v is a bijection onto the ordinals. Axioms 17 and 18 hold by rules 1 and 2. Axioms 16 and 19 hold by 6.2 and 6.3. ∎

**7.2.** IA proves that ZFC is consistent. If ZFC is consistent, ZFC does not interpret IA.

*Proof.* KM proves the consistency of ZFC [\[10\]](https://doi.org/10.4064/fm-37-1-111-124) [\[11\]](https://arxiv.org/abs/1804.09526), and IA interprets KM. If ZFC interpreted IA, it would interpret its own consistency statement together with basic arithmetic. By the general form of Gödel’s second incompleteness theorem [\[12\]](https://doi.org/10.4064/fm-49-1-35-92) [\[13\]](https://doi.org/10.2307/2274231), no consistent axiomatizable theory does that. ∎

**7.3.** Suppose ZFC with an inaccessible cardinal is consistent. Then no formula in the other symbols of IA, even with parameters, defines a function v satisfying Valuation 1 and Uniqueness, provably from the axioms that do not mention v.

*Proof.* Start from a model with an inaccessible κ. A standard symmetric extension [\[5\]](https://doi.org/10.1007/3-540-44761-X) [\[14\]](https://libcat.library.tamu.edu/Record/in00000133189) gives a model of ZF in which κ is still regular and a limit of cardinals, but the subsets of ω cannot be well-ordered. In that model, take the ordinals below κ, with all their subsets as classes. Axioms 1–12 and 19 hold. A definable v as described would give a one-one map from the subsets of ω into κ, and so a well-order of them, a contradiction. ∎

## 8. Corrections to the posted system

IA differs from the posted system in its arithmetic and in the ordinal l used for pairing. Both changes are necessary, because the posted versions fail.

**Commutative multiplication is inconsistent.** The posted axioms include a + b = b + a, a × b = b × a and a × S(b) = a + (a × b), with limit clauses for λ + ζ and λ × ζ when λ ≥ ζ. Let A = ω × ω and B = A × ω. Compute S(A) × S(ω) in two ways:

- S(A) × ω = ω × S(A) = ω + (ω × A) = ω + B = B + ω. So S(A) × S(ω) = S(A) + (B + ω) = S((B + ω) + A).
- S(ω) × A = A × S(ω) = A + (A × ω) = A + B = B + A. So S(ω) × S(A) = S(ω) + (B + A) = S((B + A) + ω).

By commutativity and because S is one-one, (B + ω) + A = (B + A) + ω. But (B + ω) + (ω × n) = B + (ω × S(n)) < B + A for 0 < n < ω, and these ω × n are cofinal in A, so the left side is B + A. The right side is greater than B + A. This is a contradiction. IA therefore uses ordinary ordinal arithmetic, in which + and × still commute on finite numbers.

**Pairing with the least limit is not one-to-one.** If l is only the least limit above a and b, then ⟨0, 1⟩ uses l = ω and equals ω × ω. The pair ⟨ω, 0⟩ uses l = ω × 2 and equals (ω × 2) × ω, which is also ω × ω. Requiring l to be closed under × removes all such collisions, by 4.2.

**Smaller changes.** The limit is defined with ≥ in place of a strict inequality, since the strict form would make 0 × ω equal to 1. The axiom No Largest is stated explicitly. Valuation 4 is added to match Ackermann’s coding on finite numbers.

## References

1. Z. Al-Johar, [Can Set Theory be turned into Infinite Arithmetic?](https://mathoverflow.net/questions/456029/can-set-theory-be-turned-into-infinite-arithmetic) MathOverflow, October 2023. *The posted system that IA corrects, and its membership relation.*
2. Z. Al-Johar, [Can set theory be interpreted in infinite arithmetic?](https://mathoverflow.net/questions/455265/can-set-theory-be-interpreted-in-infinite-arithmetic) MathOverflow, September 2023. *The earlier first-order system.*
3. W. Ackermann, [Die Widerspruchsfreiheit der allgemeinen Mengenlehre](https://doi.org/10.1007/BF01594179), Mathematische Annalen 114 (1937), 305–315. *The coding of finite sets by numbers: summary and 6.1.*
4. R. Kaye and T. L. Wong, [On interpretations of arithmetic and set theory](https://doi.org/10.1305/ndjfl/1193667707), Notre Dame Journal of Formal Logic 48 (2007), 497–510. *Modern account of Ackermann’s interpretation, cited in the posted question.*
5. T. Jech, [Set Theory: The Third Millennium Edition](https://doi.org/10.1007/3-540-44761-X), Springer, 2003. *Ordinals and their arithmetic: section 2 and 7.1. Symmetric extensions: 7.3.*
6. F. Hartogs, [Über das Problem der Wohlordnung](https://doi.org/10.1007/BF01458215), Mathematische Annalen 76 (1915), 438–443. *The argument adapted in 6.3.*
7. J. L. Kelley, [General Topology](https://search.worldcat.org/oclc/1365153), Van Nostrand, 1955, appendix. *Kelley–Morse class theory: section 7.*
8. A. P. Morse, [A Theory of Sets](https://ci.nii.ac.jp/ncid/BA07858494), Academic Press, 1965. *Kelley–Morse class theory: section 7.*
9. A. Tarski, A. Mostowski and R. M. Robinson, [Undecidable Theories](https://catalog.hathitrust.org/Record/004484614), North-Holland, 1953. *Interpretations between theories: section 7.*
10. A. Mostowski, [Some impredicative definitions in the axiomatic set-theory](https://doi.org/10.4064/fm-37-1-111-124), Fundamenta Mathematicae 37 (1950), 111–124; [correction](https://doi.org/10.4064/fm-38-1-238), 38 (1951), 238. *Truth for set theory defined with classes, behind the consistency proof in 7.2.*
11. K. J. Williams, [The Structure of Models of Second-order Set Theories](https://arxiv.org/abs/1804.09526), PhD thesis, City University of New York, 2018. *Modern account of Kelley–Morse and its strength: 7.2.*
12. S. Feferman, [Arithmetization of metamathematics in a general setting](https://doi.org/10.4064/fm-49-1-35-92), Fundamenta Mathematicae 49 (1960), 35–92. *Incompleteness and interpretations: 7.2.*
13. P. Pudlák, [Cuts, consistency statements and interpretations](https://doi.org/10.2307/2274231), Journal of Symbolic Logic 50 (1985), 423–441. *General form of the second incompleteness theorem: 7.2.*
14. T. Jech, [The Axiom of Choice](https://libcat.library.tamu.edu/Record/in00000133189), North-Holland, 1973. *Symmetric extensions in which choice fails: 7.3.*
15. [InfiniteArithmetic](https://github.com/zaljohar/InfiniteArithmetic), GitHub repository, 2026. *The Lean proofs and verification reports for this paper.*
16. L. de Moura and S. Ullrich, [The Lean 4 Theorem Prover and Programming Language](https://doi.org/10.1007/978-3-030-79876-5_37), CADE 28, LNAI 12699, Springer, 2021, 625–635. *The proof assistant.*
17. The mathlib Community, [The Lean Mathematical Library](https://doi.org/10.1145/3372885.3373824), CPP 2020, ACM, 367–381. *The library used, including its ordinals and first-order logic.*
18. Z. Al-Johar, [MAC-NF](https://github.com/zaljohar/MAC-NF), GitHub repository. *Source of the proof calculus and its completeness theorem in the Lean code.*
19. [Comparator](https://github.com/leanprover/comparator), GitHub repository, now part of Lean. *Compares the proved statements and axioms with the intended ones.*
20. M. Carneiro, [Lean4Lean: Verifying a Typechecker for Lean, in Lean](https://arxiv.org/abs/2403.14064), arXiv:2403.14064. *Proof checker.*
21. [nanoda](https://github.com/ammkrn/nanoda_lib), GitHub repository. *Proof checker written in Rust.*
22. [con-leche](https://github.com/leanprover/con-leche), GitHub repository. *Proof checker with a consistency proof in Lean.*
23. [con-ron](https://github.com/leanprover/con-ron), GitHub repository. *Port of con-leche to Rust.*
