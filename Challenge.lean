import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Common

/-!
# All definitions used by the results

This file is the specification: reading it is enough to know what the theorems
in `InfArith/Results.lean` say. `Challenge.lean` repeats it word for word.
-/

/-! ## The proof calculus -/
section
namespace Ground
open FirstOrder Language
abbrev Terms (L : Language.{0,0}) := L.Term ℕ
abbrev Env (L : Language.{0,0}) (n : ℕ) := Fin n → Terms L
abbrev Form (L : Language.{0,0}) (n : ℕ) := L.BoundedFormula Empty n
inductive Node (L : Language.{0,0}) where
  | eq (s t : Terms L)
  | rel {k : ℕ} (r : L.Relations k) (ts : Env L k)
  | holds {n : ℕ} (φ : Form L n) (w : Env L n)
variable {L : Language.{0,0}} {n k : ℕ}
def entry (s : L.Sentence) : Node L := .holds s Fin.elim0
def plug (w : Env L n) (t : L.Term (Empty ⊕ Fin n)) : Terms L :=
  t.subst (Sum.elim Empty.elim w)
def inst : Node L → Option (ℕ → Node L)
  | .holds (.all φ) w => some (fun i => .holds φ (Fin.snoc w (.var i)))
  | _ => none
structure Laws (T : L.Theory) (P : Node L → Prop) : Prop where
  theory : ∀ s ∈ T, P (entry s)
  eqv : Equivalence (fun s t => P (.eq s t))
  func : ∀ {k} (f : L.Functions k) (u v : Env L k),
    (∀ i, P (.eq (u i) (v i))) → P (.eq (.func f u) (.func f v))
  rel : ∀ {k} (r : L.Relations k) (u v : Env L k),
    (∀ i, P (.eq (u i) (v i))) → (P (.rel r u) ↔ P (.rel r v))
  bot : ∀ {n} (w : Env L n), ¬ P (.holds .falsum w)
  eq : ∀ {n} (w : Env L n) (s t : L.Term (Empty ⊕ Fin n)),
    P (.holds (.equal s t) w) ↔ P (.eq (plug w s) (plug w t))
  atom : ∀ {n k} (w : Env L n) (r : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)),
    P (.holds (.rel r ts) w) ↔ P (.rel r (fun i => plug w (ts i)))
  imp : ∀ {n} (w : Env L n) (p q : Form L n),
    P (.holds (.imp p q) w) ↔ (P (.holds p w) → P (.holds q w))
  all : ∀ {n} (w : Env L n) (p : Form L (n+1)) (t : Terms L),
    P (.holds (.all p) w) → P (.holds p (Fin.snoc w t))
end Ground
end

/-! ### parameters of a node -/
section
namespace Ground
open FirstOrder Language
variable {L : Language.{0,0}} {n : ℕ}
def supp : Node L → Finset ℕ
  | .eq s t => s.varFinset ∪ t.varFinset
  | .rel _ ts => Finset.univ.biUnion fun j => (ts j).varFinset
  | .holds _ w => Finset.univ.biUnion fun j => (w j).varFinset
variable {M : Type} [L.Structure M]
end Ground
end

/-! ### refutation trees -/
section
namespace Tableau
/-- Finite proof trees. The witness rule introduces a fresh parameter. -/
inductive Refute {A : Type} (bad : List (Bool × A) → Prop) (supp : A → Finset ℕ)
    (inst : A → Option (ℕ → A)) : List (Bool × A) → Prop where
  | clash {Γ Δ} (hbad : bad Δ) (sub : Δ ⊆ Γ) : Refute bad supp inst Γ
  | opposite {Γ a} (pos : (true, a) ∈ Γ) (neg : (false, a) ∈ Γ) : Refute bad supp inst Γ
  | cut {Γ} (a : A) (pos : Refute bad supp inst ((true, a) :: Γ))
      (neg : Refute bad supp inst ((false, a) :: Γ)) : Refute bad supp inst Γ
  | witness {Γ a f} (neg : (false, a) ∈ Γ) (hi : inst a = some f)
      (i : ℕ) (fresh : ∀ q ∈ Γ, i ∉ supp q.2)
      (next : Refute bad supp inst ((false, f i) :: Γ)) : Refute bad supp inst Γ
end Tableau
end

/-! ### initial clauses -/
section
namespace Ground
open FirstOrder Language Tableau
variable {L : Language.{0,0}} {n k : ℕ}
def pointwise (u v : Env L k) : List (Bool × Node L) :=
  List.ofFn fun i => (true, .eq (u i) (v i))
inductive Bad (T : L.Theory) : List (Bool × Node L) → Prop where
  | source (s : L.Sentence) (hs : s ∈ T) : Bad T [(false,entry s)]
  | refl (s : Terms L) : Bad T [(false,.eq s s)]
  | symm (s t : Terms L) : Bad T [(true,.eq s t),(false,.eq t s)]
  | trans (s t u : Terms L) : Bad T [(true,.eq s t),(true,.eq t u),(false,.eq s u)]
  | func {k : ℕ} (f : L.Functions k) (u v : Env L k) :
      Bad T ((false,.eq (.func f u) (.func f v)) :: pointwise u v)
  | rel {k : ℕ} (r : L.Relations k) (u v : Env L k) :
      Bad T ((true,.rel r u) :: (false,.rel r v) :: pointwise u v)
  | bot {n : ℕ} (w : Env L n) : Bad T [(true,.holds .falsum w)]
  | eq {n : ℕ} (w : Env L n) (s t : L.Term (Empty ⊕ Fin n)) (b : Bool) :
      Bad T [(b,.holds (.equal s t) w),(!b,.eq (plug w s) (plug w t))]
  | atom {n k : ℕ} (w : Env L n) (r : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) (b : Bool) :
      Bad T [(b,.holds (.rel r ts) w),(!b,.rel r (fun i => plug w (ts i)))]
  | mp {n : ℕ} (w : Env L n) (p q : Form L n) :
      Bad T [(true,.holds (.imp p q) w),(true,.holds p w),(false,.holds q w)]
  | impLeft {n : ℕ} (w : Env L n) (p q : Form L n) :
      Bad T [(false,.holds (.imp p q) w),(false,.holds p w)]
  | impRight {n : ℕ} (w : Env L n) (p q : Form L n) :
      Bad T [(false,.holds (.imp p q) w),(true,.holds q w)]
  | all {n : ℕ} (w : Env L n) (p : Form L (n+1)) (t : Terms L) :
      Bad T [(true,.holds (.all p) w),(false,.holds p (Fin.snoc w t))]
variable {T : L.Theory} {P : Node L → Prop}
end Ground
end

/-! ### consistency -/
section
namespace Ground
open FirstOrder Language Tableau
variable {L : Language.{0,0}} {T : L.Theory}
abbrev Derivation (T : L.Theory) (Γ : List (Bool × Node L)) : Prop :=
  Refute (Bad T) supp inst Γ
def Consistent (T : L.Theory) : Prop := ¬ Derivation T []
end Ground
end

/-! ## Two-sorted formulas and structures -/
section
namespace InfArith
universe u
/-- Prepend a value to an environment. -/
def scons {α : Type u} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | n+1 => s n
/-- An interpretation of the primitives. -/
structure Str (O K : Type u) where
  lt : O → O → Prop
  add : O → O → O
  mul : O → O → O
  mem : O → K → Prop
  val : K → O
/-- Ordinal terms. -/
inductive Tm where
  | var (i : ℕ)
  | add (s t : Tm)
  | mul (s t : Tm)
  | val (X : ℕ)
/-- Formulas, with quantifiers over ordinals and over classes. -/
inductive Fm where
  | lt (s t : Tm)
  | eq (s t : Tm)
  | mem (s : Tm) (X : ℕ)
  | ceq (X Y : ℕ)
  | bot
  | imp (p q : Fm)
  | allO (p : Fm)
  | allC (p : Fm)
namespace Fm
def neg (p : Fm) : Fm := .imp p .bot
def and (p q : Fm) : Fm := neg (.imp p (neg q))
def or (p q : Fm) : Fm := .imp (neg p) q
def iff (p q : Fm) : Fm := and (.imp p q) (.imp q p)
def exO (p : Fm) : Fm := neg (.allO (neg p))
def exC (p : Fm) : Fm := neg (.allC (neg p))
end Fm
/-- Rename the variables of a term. -/
def Tm.ren (f g : ℕ → ℕ) : Tm → Tm
  | var i => var (f i)
  | add s t => add (s.ren f g) (t.ren f g)
  | mul s t => mul (s.ren f g) (t.ren f g)
  | val X => val (g X)
/-- Rename under one more binder. -/
def up (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n + 1
/-- Capture-avoiding renaming of free variables. -/
def Fm.ren : (f g : ℕ → ℕ) → Fm → Fm
  | f, g, lt s t => lt (s.ren f g) (t.ren f g)
  | f, g, eq s t => eq (s.ren f g) (t.ren f g)
  | f, g, mem s X => mem (s.ren f g) (g X)
  | _, g, ceq X Y => ceq (g X) (g Y)
  | _, _, bot => bot
  | f, g, imp p q => imp (p.ren f g) (q.ren f g)
  | f, g, allO p => allO (p.ren (up f) g)
  | f, g, allC p => allC (p.ren f (up g))
/-- Weaken a term by `n` further ordinal variables. -/
def Tm.lift (n : ℕ) (t : Tm) : Tm := t.ren (· + n) id
/-- Weaken a term by one further class variable. -/
def Tm.liftC (t : Tm) : Tm := t.ren id (·+1)
variable {O K : Type u} (S : Str O K)
def Str.tm (s : ℕ → O) (t : ℕ → K) : Tm → O
  | .var i => s i
  | .add a b => S.add (tm s t a) (tm s t b)
  | .mul a b => S.mul (tm s t a) (tm s t b)
  | .val X => S.val (t X)
/-- Tarskian satisfaction. -/
def Str.sat : (ℕ → O) → (ℕ → K) → Fm → Prop
  | s, t, .lt a b => S.lt (S.tm s t a) (S.tm s t b)
  | s, t, .eq a b => S.tm s t a = S.tm s t b
  | s, t, .mem a X => S.mem (S.tm s t a) (t X)
  | _, t, .ceq X Y => t X = t Y
  | _, _, .bot => False
  | s, t, .imp p q => sat s t p → sat s t q
  | s, t, .allO p => ∀ x, sat (scons x s) t p
  | s, t, .allC p => ∀ X, sat s (scons X t) p
variable {S} {s : ℕ → O} {t : ℕ → K}
section sat
open Fm
end sat
end InfArith
end

/-! ## Notions and axioms of IA -/
section
namespace InfArith
universe u
variable {O K : Type u} (S : Str O K)
namespace Str
/-- `z` is the least ordinal. -/
def IsZero (z : O) : Prop := ∀ y, ¬ S.lt y z
/-- `y` is the least ordinal above `x`. -/
def IsSucc (x y : O) : Prop := S.lt x y ∧ ∀ z, S.lt x z → ¬ S.lt z y
/-- `l` is a limit. -/
def IsLim (l : O) : Prop := (∃ k, S.lt k l) ∧ ∀ r, S.lt r l → ∃ q, S.lt r q ∧ S.lt q l
/-- `l` may be used to pair `a` and `b`. -/
def Suits (l a b : O) : Prop :=
  S.IsLim l ∧ S.lt a l ∧ S.lt b l ∧ ∀ x y, S.lt x l → S.lt y l → S.lt (S.mul x y) l
/-- `p = ⟨a,b⟩`. -/
def IsPair (p a b : O) : Prop :=
  ∃ l, S.Suits l a b ∧ (∀ m, S.Suits m a b → ¬ S.lt m l) ∧
    p = S.add (S.mul (S.mul l l) b) (S.mul l a)
/-- Digit `y` of `X` is recorded as `0`. -/
def Bit0 (X : K) (y : O) : Prop := ∃ z p, S.IsZero z ∧ S.IsPair p y z ∧ S.mem p X
/-- Digit `y` of `X` is recorded as `1`. -/
def Bit1 (X : K) (y : O) : Prop :=
  ∃ z o p, S.IsZero z ∧ S.IsSucc z o ∧ S.IsPair p y o ∧ S.mem p X
/-- `X` is a numeral of length `l`. -/
def IsNum (X : K) (l : O) : Prop :=
  (∀ p, S.mem p X → ∃ y z o, S.lt y l ∧ S.IsZero z ∧ S.IsSucc z o ∧
      (S.IsPair p y z ∨ S.IsPair p y o)) ∧
  (∀ y, S.lt y l → ((S.Bit0 X y ∨ S.Bit1 X y) ∧ ¬ (S.Bit0 X y ∧ S.Bit1 X y))) ∧
  (∀ y, S.Bit1 X y → S.lt y l) ∧
  (∀ k, (∀ y, S.Bit1 X y → S.lt y k) → ¬ S.lt k l)
/-- Set membership: digit `y` of `x` is `1`. -/
def E (y x : O) : Prop := ∃ X l, S.IsNum X l ∧ S.val X = x ∧ S.Bit1 X y
/-- `F` is a one-one function from the ordinals below `x` into those below `y`. -/
def Inj (F : K) (x y : O) : Prop :=
  (∀ a, S.lt a x → ∃ b p, S.lt b y ∧ S.IsPair p a b ∧ S.mem p F) ∧
  (∀ a b c d p q, S.lt a x → S.lt c x → S.IsPair p a b → S.IsPair q c d →
    S.mem p F → S.mem q F → (a = c ↔ b = d))
/-- `x` is a cardinal. -/
def IsCard (x : O) : Prop := ∀ y, S.lt y x → ¬ ∃ F, S.Inj F x y
end Str
namespace F
open Fm
local notation "o" => Tm.var
def isZero (z : Tm) : Fm := .allO (neg (.lt (o 0) (z.lift 1)))
def isSucc (x y : Tm) : Fm :=
  .and (.lt x y) (.allO (.imp (.lt (x.lift 1) (o 0)) (neg (.lt (o 0) (y.lift 1)))))
def isLim (l : Tm) : Fm :=
  .and (exO (.lt (o 0) (l.lift 1)))
    (.allO (.imp (.lt (o 0) (l.lift 1))
      (exO (.and (.lt (o 1) (o 0)) (.lt (o 0) (l.lift 2))))))
def suits (l a b : Tm) : Fm :=
  .and (isLim l) (.and (.lt a l) (.and (.lt b l)
    (.allO (.allO (.imp (.lt (o 1) (l.lift 2)) (.imp (.lt (o 0) (l.lift 2))
      (.lt (.mul (o 1) (o 0)) (l.lift 2))))))))
def isPair (p a b : Tm) : Fm :=
  exO (.and (suits (o 0) (a.lift 1) (b.lift 1))
    (.and (.allO (.imp (suits (o 0) (a.lift 2) (b.lift 2)) (neg (.lt (o 0) (o 1)))))
      (.eq (p.lift 1) (.add (.mul (.mul (o 0) (o 0)) (b.lift 1)) (.mul (o 0) (a.lift 1))))))
def bit0 (X : ℕ) (y : Tm) : Fm :=
  exO (exO (.and (isZero (o 1)) (.and (isPair (o 0) (y.lift 2) (o 1)) (.mem (o 0) X))))
def bit1 (X : ℕ) (y : Tm) : Fm :=
  exO (exO (exO (.and (isZero (o 2)) (.and (isSucc (o 2) (o 1))
    (.and (isPair (o 0) (y.lift 3) (o 1)) (.mem (o 0) X))))))
def isNum (X : ℕ) (l : Tm) : Fm :=
  .and (.allO (.imp (.mem (o 0) X) (exO (exO (exO (.and (.lt (o 2) ((l.lift 1).lift 3))
      (.and (isZero (o 1)) (.and (isSucc (o 1) (o 0))
        (.or (isPair (o 3) (o 2) (o 1)) (isPair (o 3) (o 2) (o 0)))))))))))
  (.and (.allO (.imp (.lt (o 0) (l.lift 1))
      (.and (.or (bit0 X (o 0)) (bit1 X (o 0))) (neg (.and (bit0 X (o 0)) (bit1 X (o 0)))))))
  (.and (.allO (.imp (bit1 X (o 0)) (.lt (o 0) (l.lift 1))))
    (.allO (.imp (.allO (.imp (bit1 X (o 0)) (.lt (o 0) (o 1)))) (neg (.lt (o 0) (l.lift 1)))))))
/-- The formula interpreting `∈`, for ordinal variables `y` and `x`. -/
def e (y x : ℕ) : Fm :=
  exC (exO (.and (isNum 0 (o 0)) (.and (.eq (.val 0) (o (x+1))) (bit1 0 (o (y+1))))))
def inj (F : ℕ) (x y : Tm) : Fm :=
  .and (.allO (.imp (.lt (o 0) (x.lift 1)) (exO (exO (.and (.lt (o 1) ((y.lift 1).lift 2))
      (.and (isPair (o 0) (o 2) (o 1)) (.mem (o 0) F)))))))
    (.allO (.allO (.allO (.allO (.allO (.allO
      (.imp (.lt (o 5) ((x.lift 3).lift 3)) (.imp (.lt (o 3) ((x.lift 3).lift 3))
      (.imp (isPair (o 1) (o 5) (o 4)) (.imp (isPair (o 0) (o 3) (o 2))
      (.imp (.mem (o 1) F) (.imp (.mem (o 0) F)
        (.iff (.eq (o 5) (o 3)) (.eq (o 4) (o 2)))))))))))))))
def isCard (x : Tm) : Fm :=
  .allO (.imp (.lt (o 0) (x.lift 1)) (neg (exC (inj 0 (x.lift 1).liftC (o 0)))))
end F
section
variable {S} {s : ℕ → O} {t : ℕ → K}
end
namespace Ax
open Fm
local notation "o" => Tm.var
def irrefl : Fm := .allO (neg (.lt (o 0) (o 0)))
def trans : Fm := .allO (.allO (.allO
  (.imp (.lt (o 2) (o 1)) (.imp (.lt (o 1) (o 0)) (.lt (o 2) (o 0))))))
def connected : Fm := .allO (.allO
  (.imp (neg (.eq (o 1) (o 0))) (.or (.lt (o 1) (o 0)) (.lt (o 0) (o 1)))))
/-- `φ` has `x` as variable 0; all other variables are parameters. -/
def wellFounded (φ : Fm) : Fm :=
  .imp (exO φ) (exO (.and φ (.allO (.imp (φ.ren (up (·+1)) id) (neg (.lt (o 0) (o 1)))))))
def noLargest : Fm := .allO (exO (.lt (o 1) (o 0)))
def infinity : Fm := exO (F.isLim (o 0))
/-- `ψ` has `x` as variable 0. `φ` has `x`, `y` as variables 0, 1. The bound
`l` is the parameter 0 of both. -/
def replacement (φ ψ : Fm) : Fm :=
  .imp (.and
    (.allO (.imp ψ (exO (.and (.lt (o 0) (o 2))
      (φ.ren (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+2) id)))))
    (.allO (.allO (.allO (.allO
      (.imp (φ.ren (fun n => match n with | 0 => 3 | 1 => 2 | n+2 => n+4) id)
      (.imp (φ.ren (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+4) id)
        (.iff (.eq (o 3) (o 1)) (.eq (o 2) (o 0))))))))))
  (exO (.allO (.imp (ψ.ren (up (·+1)) id) (.lt (o 0) (o 1)))))
def addZero : Fm := .allO (.allO (.imp (F.isZero (o 0)) (.eq (.add (o 1) (o 0)) (o 1))))
def addSucc : Fm := .allO (.allO (.allO
  (.imp (F.isSucc (o 1) (o 0)) (F.isSucc (.add (o 2) (o 1)) (.add (o 2) (o 0))))))
/-- `a + l` is the least `x` with `x ≥ a + α` for all `α < l`. -/
def addLim : Fm := .allO (.allO (.imp (F.isLim (o 0)) (.and
  (.allO (.imp (.lt (o 0) (o 1)) (neg (.lt (.add (o 2) (o 1)) (.add (o 2) (o 0))))))
  (.allO (.imp (.allO (.imp (.lt (o 0) (o 2)) (neg (.lt (o 1) (.add (o 3) (o 0))))))
    (neg (.lt (o 0) (.add (o 2) (o 1)))))))))
def mulZero : Fm := .allO (.allO (.imp (F.isZero (o 0)) (.eq (.mul (o 1) (o 0)) (o 0))))
def mulSucc : Fm := .allO (.allO (.allO
  (.imp (F.isSucc (o 1) (o 0)) (.eq (.mul (o 2) (o 0)) (.add (.mul (o 2) (o 1)) (o 2))))))
def mulLim : Fm := .allO (.allO (.imp (F.isLim (o 0)) (.and
  (.allO (.imp (.lt (o 0) (o 1)) (neg (.lt (.mul (o 2) (o 1)) (.mul (o 2) (o 0))))))
  (.allO (.imp (.allO (.imp (.lt (o 0) (o 2)) (neg (.lt (o 1) (.mul (o 3) (o 0))))))
    (neg (.lt (o 0) (.mul (o 2) (o 1)))))))))
def extensionality : Fm := .allC (.allC
  (.imp (.allO (.iff (.mem (o 0) 1) (.mem (o 0) 0))) (.ceq 1 0)))
/-- `φ` has `y` as variable 0. The new class is not free in `φ`. -/
def comprehension (φ : Fm) : Fm := exC (.allO (.iff (.mem (o 0) 0) (φ.ren id (·+1))))
def uniqueness : Fm := .allC (.allC (.allO (.allO
  (.imp (F.isNum 1 (o 1)) (.imp (F.isNum 0 (o 0)) (.imp (.eq (.val 1) (.val 0)) (.ceq 1 0)))))))
def totality : Fm := .allO (exC (exO (.and (F.isNum 0 (o 0)) (.eq (.val 0) (o 1)))))
def valuation2 : Fm := .allC (.allO (.allO
  (.imp (F.isNum 0 (o 1)) (.imp (F.bit1 0 (o 0)) (.lt (o 0) (.val 0))))))
def valuation3 : Fm := .allC (.allC (.allO (.allO
  (.imp (F.isNum 1 (o 1)) (.imp (F.isNum 0 (o 0))
    (.imp (.lt (o 1) (o 0)) (.lt (.val 1) (.val 0))))))))
/-- Same finite length `l`: a `1` at the highest differing position `y` wins. -/
def valuation4 : Fm := .allC (.allC (.allO (.allO
  (.imp (F.isNum 1 (o 1)) (.imp (F.isNum 0 (o 1))
    (.imp (.allO (.imp (F.isLim (o 0)) (.lt (o 2) (o 0))))
    (.imp (.lt (o 0) (o 1)) (.imp (F.bit0 1 (o 0)) (.imp (F.bit1 0 (o 0))
    (.imp (.allO (.imp (.lt (o 1) (o 0)) (.iff (F.bit1 1 (o 0)) (F.bit1 0 (o 0)))))
      (.lt (.val 1) (.val 0))))))))))))
def successorCardinals : Fm := .allO (exO (.and (.lt (o 1) (o 0)) (F.isCard (o 0))))
end Ax
/-- Order and classes. -/
inductive OrdAx : Fm → Prop
  | irrefl : OrdAx Ax.irrefl
  | trans : OrdAx Ax.trans
  | connected : OrdAx Ax.connected
  | wellFounded (φ) : OrdAx (Ax.wellFounded φ)
  | noLargest : OrdAx Ax.noLargest
  | infinity : OrdAx Ax.infinity
  | replacement (φ ψ) : OrdAx (Ax.replacement φ ψ)
  | extensionality : OrdAx Ax.extensionality
  | comprehension (φ) : OrdAx (Ax.comprehension φ)
/-- Order, classes and arithmetic. -/
inductive Base : Fm → Prop
  | ord {φ} : OrdAx φ → Base φ
  | addZero : Base Ax.addZero
  | addSucc : Base Ax.addSucc
  | addLim : Base Ax.addLim
  | mulZero : Base Ax.mulZero
  | mulSucc : Base Ax.mulSucc
  | mulLim : Base Ax.mulLim
/-- The axioms from which everything is proved: all except the redundant
Valuation 2 and Successor Cardinals and the optional Valuation 4. Valuation 1
says that `val` is defined at numerals, which holds because `val` is a total
function symbol. -/
inductive Core : Fm → Prop
  | base {φ} : Base φ → Core φ
  | uniqueness : Core Ax.uniqueness
  | totality : Core Ax.totality
  | valuation3 : Core Ax.valuation3
/-- The full list of axioms. -/
inductive IA : Fm → Prop
  | core {φ} : Core φ → IA φ
  | valuation2 : IA Ax.valuation2
  | valuation4 : IA Ax.valuation4
  | successorCardinals : IA Ax.successorCardinals
/-- `S` satisfies every axiom in `A`, for all values of the parameters. -/
def Str.Models (A : Fm → Prop) : Prop := ∀ φ, A φ → ∀ s t, S.sat s t φ
end InfArith
end

/-! ## ZFC -/
section
namespace InfArith
universe u
inductive SFm where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | bot
  | imp (p q : SFm)
  | all (p : SFm)
namespace SFm
def neg (p : SFm) : SFm := .imp p .bot
def and (p q : SFm) : SFm := neg (.imp p (neg q))
def or (p q : SFm) : SFm := .imp (neg p) q
def iff (p q : SFm) : SFm := and (.imp p q) (.imp q p)
def ex (p : SFm) : SFm := neg (.all (neg p))
/-- renaming of free variables -/
def ren : (ℕ → ℕ) → SFm → SFm
  | f, mem i j => mem (f i) (f j)
  | f, eq i j => eq (f i) (f j)
  | _, bot => bot
  | f, imp p q => imp (p.ren f) (q.ren f)
  | f, all p => all (p.ren (up f))
end SFm
/-- satisfaction in a set `M` with a binary relation -/
def SFm.sat {M : Type u} (E : M → M → Prop) : (ℕ → M) → SFm → Prop
  | s, .mem i j => E (s i) (s j)
  | s, .eq i j => s i = s j
  | _, .bot => False
  | s, .imp p q => sat E s p → sat E s q
  | s, .all p => ∀ x, sat E (scons x s) p
section
variable {M : Type u} {E : M → M → Prop} {s : ℕ → M}
namespace SFm
end SFm
end
namespace ZF
open SFm
/-- sets with the same elements are equal -/
def extensionality : SFm := .all (.all (.imp (.all (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
/-- a nonempty `x` has an element `y` disjoint from `x` -/
def foundation : SFm := .all (.imp (ex (.mem 0 1))
  (ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (neg (.mem 0 2)))))))
def pairing : SFm := .all (.all (ex (.all (.iff (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))))))
def union : SFm := .all (ex (.all (.iff (.mem 0 1) (ex (.and (.mem 0 3) (.mem 1 0))))))
def powerSet : SFm := .all (ex (.all (.iff (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))))
/-- a set containing an empty set and, with each `y`, a set `y ∪ {y}` -/
def infinity : SFm := ex (.and
  (ex (.and (.mem 0 1) (.all (neg (.mem 0 1)))))
  (.all (.imp (.mem 0 1) (ex (.and (.mem 0 2)
    (.all (.iff (.mem 0 1) (.or (.mem 0 2) (.eq 0 2)))))))))
/-- variables `z, x, …` seen from the context `z, y, x, …` -/
def sepRen : ℕ → ℕ | 0 => 0 | n+1 => n+2
/-- variables `u, w, x, …` seen from `w', w, u, x, …` -/
def replRen1 : ℕ → ℕ | 0 => 2 | 1 => 1 | n+2 => n+3
/-- variables `u, w', x, …` seen from `w', w, u, x, …` -/
def replRen2 : ℕ → ℕ | 0 => 2 | 1 => 0 | n+2 => n+3
/-- variables `u, w, x, …` seen from `u, w, y, x, …` -/
def replRen3 : ℕ → ℕ | 0 => 0 | 1 => 1 | n+2 => n+3
/-- `{z ∈ x : φ}`; in `φ`, variable 0 is `z` and variable 1 is `x`. -/
def separation (φ : SFm) : SFm := .all (ex (.all (.iff (.mem 0 1) (.and (.mem 0 2)
  (φ.ren sepRen)))))
/-- the image of `x` under `φ`; in `φ`, variables 0, 1, 2 are the input `u`,
the output `w` and the set `x`. -/
def replacement (φ : SFm) : SFm := .all (.imp
  (.all (.imp (.mem 0 1) (.all (.all (.imp
    (φ.ren replRen1)
    (.imp (φ.ren replRen2) (.eq 1 0)))))))
  (ex (.all (.iff (.mem 0 1) (ex (.and (.mem 0 3)
    (φ.ren replRen3)))))))
/-- a set of nonempty pairwise disjoint sets has a transversal -/
def choice : SFm := .all (.imp
  (.and (.all (.imp (.mem 0 1) (ex (.mem 0 1))))
    (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2) (.imp (ex (.and (.mem 0 2) (.mem 0 1)))
      (.eq 1 0)))))))
  (ex (.all (.imp (.mem 0 2) (ex (.and (.and (.mem 0 1) (.mem 0 2))
    (.all (.imp (.and (.mem 0 2) (.mem 0 3)) (.eq 0 1)))))))))
end ZF
/-- The axioms of ZFC. -/
inductive ZFC : SFm → Prop
  | extensionality : ZFC ZF.extensionality
  | foundation : ZFC ZF.foundation
  | pairing : ZFC ZF.pairing
  | union : ZFC ZF.union
  | powerSet : ZFC ZF.powerSet
  | infinity : ZFC ZF.infinity
  | separation (φ) : ZFC (ZF.separation φ)
  | replacement (φ) : ZFC (ZF.replacement φ)
  | choice : ZFC ZF.choice
/-- The interpretation: sets are ordinals, `=` is `=`, and `∈` is digit membership. -/
def SFm.interp : SFm → Fm
  | mem i j => F.e i j
  | eq i j => .eq (.var i) (.var j)
  | bot => .bot
  | imp p q => .imp p.interp q.interp
  | all p => .allO p.interp
end InfArith
end

/-! ## First-order theories and provability -/
section
namespace InfArith
open FirstOrder Language
universe u w
def Tm.bd : Tm → ℕ
  | var i => i+1
  | add a b => max a.bd b.bd
  | mul a b => max a.bd b.bd
  | val X => X+1
/-- all free variables are below `bd` -/
def Fm.bd : Fm → ℕ
  | lt a b => max a.bd b.bd
  | eq a b => max a.bd b.bd
  | mem a X => max a.bd (X+1)
  | ceq X Y => max (X+1) (Y+1)
  | bot => 0
  | imp p q => max p.bd q.bd
  | allO p => p.bd
  | allC p => p.bd
def SFm.bd : SFm → ℕ
  | mem i j => max (i+1) (j+1)
  | eq i j => max (i+1) (j+1)
  | bot => 0
  | imp p q => max p.bd q.bd
  | all p => p.bd
/-- prefix `n` ordinal quantifiers -/
def Fm.allsO : ℕ → Fm → Fm | 0, p => p | n+1, p => allsO n (.allO p)
/-- prefix `n` class quantifiers -/
def Fm.allsC : ℕ → Fm → Fm | 0, p => p | n+1, p => allsC n (.allC p)
def SFm.alls : ℕ → SFm → SFm | 0, p => p | n+1, p => alls n (.all p)
/-- universal closure -/
def Fm.close (p : Fm) : Fm := Fm.allsO p.bd (Fm.allsC p.bd p)
def SFm.close (p : SFm) : SFm := SFm.alls p.bd p
section
variable {O K : Type u} {S : Str O K}
end
section
variable {M : Type u} {E : M → M → Prop}
end
inductive IAFun : ℕ → Type | add : IAFun 2 | mul : IAFun 2 | val : IAFun 1
inductive IARel : ℕ → Type | cls : IARel 1 | lt : IARel 2 | mem : IARel 2
inductive ZFRel : ℕ → Type | mem : ZFRel 2
/-- the language of `IA`: `+`, `×`, `v`, "is a class", `<`, `ε` -/
def LIA : Language.{0,0} := ⟨IAFun, IARel⟩
/-- the language of set theory: `∈` -/
def LZF : Language.{0,0} := ⟨fun _ => Empty, ZFRel⟩
/-- extend a variable assignment under a quantifier -/
def push {n : ℕ} (f : ℕ → Fin n) : ℕ → Fin (n+1) := scons (Fin.last n) fun i => (f i).castSucc
def keep {n : ℕ} (f : ℕ → Fin n) : ℕ → Fin (n+1) := fun i => (f i).castSucc
abbrev vr {L : Language.{0,0}} {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := .var (.inr i)
def Tm.tr {n : ℕ} (f g : ℕ → Fin n) : Tm → LIA.Term (Empty ⊕ Fin n)
  | var i => vr (f i)
  | add a b => .func IAFun.add ![a.tr f g, b.tr f g]
  | mul a b => .func IAFun.mul ![a.tr f g, b.tr f g]
  | val X => .func IAFun.val ![vr (g X)]
/-- "is a class" -/
def isCls {n : ℕ} (a : LIA.Term (Empty ⊕ Fin n)) : LIA.BoundedFormula Empty n := .rel IARel.cls ![a]
def Fm.tr : {n : ℕ} → (f g : ℕ → Fin n) → Fm → LIA.BoundedFormula Empty n
  | _, f, g, lt a b => .rel IARel.lt ![a.tr f g, b.tr f g]
  | _, f, g, eq a b => .equal (a.tr f g) (b.tr f g)
  | _, f, g, mem a X => .rel IARel.mem ![a.tr f g, vr (g X)]
  | _, _, g, ceq X Y => .equal (vr (g X)) (vr (g Y))
  | _, _, _, bot => .falsum
  | _, f, g, imp p q => .imp (p.tr f g) (q.tr f g)
  | n, f, g, allO p => .all (.imp (.imp (isCls (vr (Fin.last n))) .falsum) (p.tr (push f) (keep g)))
  | n, f, g, allC p => .all (.imp (isCls (vr (Fin.last n))) (p.tr (keep f) (push g)))
/-- The sentence of a formula: its universal closure. The two outer variables
interpret variables that do not occur. -/
def Fm.sentence (p : Fm) : LIA.Sentence :=
  .all (.imp (.imp (isCls (vr 0)) .falsum) (.all (.imp (isCls (vr 1))
    (p.close.tr (fun _ => 0) (fun _ => 1)))))
def SFm.tr : {n : ℕ} → (ℕ → Fin n) → SFm → LZF.BoundedFormula Empty n
  | _, f, mem i j => .rel ZFRel.mem ![vr (f i), vr (f j)]
  | _, f, eq i j => .equal (vr (f i)) (vr (f j))
  | _, _, bot => .falsum
  | _, f, imp p q => .imp (p.tr f) (q.tr f)
  | _, f, all p => .all (p.tr (push f))
def SFm.sentence (p : SFm) : LZF.Sentence := .all (p.close.tr fun _ => 0)
/-- Both sorts are inhabited, and the functions take ordinals to ordinals and
classes to ordinals. -/
inductive SortAx : LIA.Sentence → Prop
  | ord : SortAx (.imp (.all (isCls (vr 0))) .falsum)
  | cls : SortAx (.imp (.all (.imp (isCls (vr 0)) .falsum)) .falsum)
  | add : SortAx (.all (.all (.imp (.imp (isCls (vr 0)) .falsum) (.imp (.imp (isCls (vr 1)) .falsum)
      (.imp (isCls (.func IAFun.add ![vr 0, vr 1])) .falsum)))))
  | mul : SortAx (.all (.all (.imp (.imp (isCls (vr 0)) .falsum) (.imp (.imp (isCls (vr 1)) .falsum)
      (.imp (isCls (.func IAFun.mul ![vr 0, vr 1])) .falsum)))))
  | val : SortAx (.all (.imp (isCls (vr 0)) (.imp (isCls (.func IAFun.val ![vr 0])) .falsum)))
/-- the first-order theory with axioms `A` -/
def Th (A : Fm → Prop) : LIA.Theory := {σ | SortAx σ ∨ ∃ φ, A φ ∧ σ = φ.sentence}
/-- the first-order theory ZFC -/
def ZFCT : LZF.Theory := {σ | ∃ φ, ZFC φ ∧ σ = φ.sentence}
section
variable {M : Type w} [LIA.Structure M]
end
section
variable {M : Type w} [LZF.Structure M]
end
/-- `T ⊢ σ`: the calculus refutes `T` with the negation of `σ`. -/
def Proves {L : Language.{0,0}} (T : L.Theory) (σ : L.Sentence) : Prop :=
  Ground.Derivation (insert σ.not T) []
end InfArith
end

/-! ## Ordinals of Lean -/
section
namespace InfArith.Position
open Ordinal Set
abbrev Ord := Ordinal.{0}
end InfArith.Position
end


section
namespace InfArith
open Ordinal Set Position
/-- ordinals, sets of ordinals, ordinary arithmetic, and any valuation -/
noncomputable def ordStr (v : Set Ord → Ord) : Str Ord (Set Ord) where
  lt := (· < ·)
  add := (· + ·)
  mul := (· * ·)
  mem := (· ∈ ·)
  val := v
variable {v : Set Ord → Ord}
end InfArith
end

/-! ## The posted versions -/
section
namespace InfArith
universe u
namespace Ax
open Fm
local notation "o" => Tm.var
def addComm : Fm := .allO (.allO (.eq (.add (o 1) (o 0)) (.add (o 0) (o 1))))
def mulComm : Fm := .allO (.allO (.eq (.mul (o 1) (o 0)) (.mul (o 0) (o 1))))
/-- `a × S(b) = a + (a × b)` -/
def mulSucc' : Fm := .allO (.allO (.allO
  (.imp (F.isSucc (o 1) (o 0)) (.eq (.mul (o 2) (o 0)) (.add (o 2) (.mul (o 2) (o 1)))))))
/-- `λ + ζ = lim (λ + α)` over `α < ζ`, for limits `ζ ≤ λ` -/
def addLim' : Fm := .allO (.allO (.imp (F.isLim (o 1)) (.imp (F.isLim (o 0))
  (.imp (neg (.lt (o 1) (o 0))) (.and
  (.allO (.imp (.lt (o 0) (o 1)) (neg (.lt (.add (o 2) (o 1)) (.add (o 2) (o 0))))))
  (.allO (.imp (.allO (.imp (.lt (o 0) (o 2)) (neg (.lt (o 1) (.add (o 3) (o 0))))))
    (neg (.lt (o 0) (.add (o 2) (o 1)))))))))))
/-- `λ × ζ = lim (λ × α)` over `α < ζ`, for limits `ζ ≤ λ` -/
def mulLim' : Fm := .allO (.allO (.imp (F.isLim (o 1)) (.imp (F.isLim (o 0))
  (.imp (neg (.lt (o 1) (o 0))) (.and
  (.allO (.imp (.lt (o 0) (o 1)) (neg (.lt (.mul (o 2) (o 1)) (.mul (o 2) (o 0))))))
  (.allO (.imp (.allO (.imp (.lt (o 0) (o 2)) (neg (.lt (o 1) (.mul (o 3) (o 0))))))
    (neg (.lt (o 0) (.mul (o 2) (o 1)))))))))))
end Ax
/-- the order and class axioms with the posted commutative arithmetic -/
inductive PostedAx : Fm → Prop
  | ord {φ} : OrdAx φ → PostedAx φ
  | addZero : PostedAx Ax.addZero
  | addSucc : PostedAx Ax.addSucc
  | addComm : PostedAx Ax.addComm
  | addLim : PostedAx Ax.addLim'
  | mulZero : PostedAx Ax.mulZero
  | mulSucc : PostedAx Ax.mulSucc'
  | mulComm : PostedAx Ax.mulComm
  | mulLim : PostedAx Ax.mulLim'
section
end
/-- the pair computed with the least limit above `a` and `b`, not required to be
closed under `×` -/
def Str.PlainPair {O K : Type u} (S : Str O K) (p a b : O) : Prop :=
  ∃ l, (S.IsLim l ∧ S.lt a l ∧ S.lt b l) ∧ (∀ m, S.IsLim m ∧ S.lt a m ∧ S.lt b m → ¬ S.lt m l) ∧
    p = S.add (S.mul (S.mul l l) b) (S.mul l a)
end InfArith
end

/-! ## The endpoints -/
namespace InfArith
universe u
open Ground
/-- **Main Theorem.** Already the core axioms prove each axiom of ZFC, read with
quantifiers over all ordinals and digit membership. -/
theorem core_proves_zfc (φ : SFm) (h : ZFC φ) : Proves (Th Core) φ.interp.sentence := by
  sorry
/-- **Main Theorem**, for the full list of axioms. -/
theorem ia_proves_zfc (φ : SFm) (h : ZFC φ) : Proves (Th IA) φ.interp.sentence := by
  sorry
/-- **Interpretation.** Every theorem of ZFC becomes a theorem of the core axioms. -/
theorem core_interprets_zfc (φ : SFm) (h : Proves ZFCT φ.sentence) :
    Proves (Th Core) φ.interp.sentence := by
  sorry
/-- **Relative consistency.** -/
theorem zfc_consistent_of_core (h : Consistent (Th Core)) : Consistent ZFCT := by
  sorry
/-- **Consistency**, in Lean's type theory. -/
theorem ia_consistent : Consistent (Th IA) := by
  sorry
theorem core_proves_valuation2 : Proves (Th Core) Ax.valuation2.sentence := by
  sorry
theorem core_proves_successorCardinals : Proves (Th Core) Ax.successorCardinals.sentence := by
  sorry
/-- **Pairing** is total, single-valued and one-to-one in every model of the
order, class and arithmetic axioms. -/
theorem pairing_total_injective {O K : Type u} [Nonempty O] [Nonempty K] (S : Str O K)
    (h : S.Models Base) : (∀ a b, ∃! p, S.IsPair p a b) ∧
    ∀ p a b a' b', S.IsPair p a b → S.IsPair p a' b' → a = a' ∧ b = b' := by
  sorry
/-- **Agreement with Ackermann.** In every model of IA, for the finite ordinals
`f 0, f 1, …`, `f j ∈ f n` holds exactly if binary digit `j` of `n` is `1`. -/
theorem ackermann_agreement {O K : Type u} [Nonempty O] [Nonempty K] (S : Str O K)
    (h : S.Models IA) (f : ℕ → O) (h0 : S.IsZero (f 0)) (h1 : ∀ n, S.IsSucc (f n) (f (n+1)))
    (j n : ℕ) : S.E (f j) (f n) ↔ n.testBit j = true := by
  sorry
/-- **The posted commutative arithmetic is inconsistent.** -/
theorem posted_inconsistent : ¬ Consistent (Th PostedAx) := by
  sorry
/-- **Pairing with the plain least limit** gives `⟨0,1⟩ = ⟨ω,0⟩`. -/
theorem plain_pair_collision (v : Set Ordinal.{0} → Ordinal.{0}) :
    (ordStr v).PlainPair (Ordinal.omega0 * Ordinal.omega0) 0 1 ∧
    (ordStr v).PlainPair (Ordinal.omega0 * Ordinal.omega0) Ordinal.omega0 0 := by
  sorry
end InfArith
