import InfArith.Definitions
import InfArith.ZFC

/-!
# The theories as sets of first-order sentences

`IA` is written in a one-sorted language with a predicate `cls` for classes, and
quantifiers are relativized. Each axiom becomes the sentence closing it under all
values of its free variables. `Proves` is derivability in the finitary calculus.
-/
namespace InfArith
open FirstOrder Language
universe u w

/-! ### Closing formulas -/

section
variable {O K : Type u} {S : Str O K}
theorem scons_eta {α : Type u} (s : ℕ → α) : scons (s 0) (fun n => s (n+1)) = s := by
  funext n; cases n <;> rfl
theorem scons_congr {α : Type u} {s s' : ℕ → α} {b : ℕ} (h : ∀ n < b, s n = s' n) (x : α) :
    ∀ n < b, scons x s n = scons x s' n := by
  intro n hn; cases n with
  | zero => rfl
  | succ n => exact h n (by omega)
theorem tm_congr (a : Tm) {s s' : ℕ → O} {t t' : ℕ → K} (hs : ∀ n < a.bd, s n = s' n)
    (ht : ∀ n < a.bd, t n = t' n) : S.tm s t a = S.tm s' t' a := by
  induction a with
  | var i => exact hs i (Nat.lt_succ_self i)
  | val X => exact congrArg S.val (ht X (Nat.lt_succ_self X))
  | add a b ha hb =>
    simp only [Tm.bd, lt_max_iff] at hs ht
    rw [tm_add, tm_add, ha (fun n h => hs n (.inl h)) (fun n h => ht n (.inl h)),
      hb (fun n h => hs n (.inr h)) (fun n h => ht n (.inr h))]
  | mul a b ha hb =>
    simp only [Tm.bd, lt_max_iff] at hs ht
    rw [tm_mul, tm_mul, ha (fun n h => hs n (.inl h)) (fun n h => ht n (.inl h)),
      hb (fun n h => hs n (.inr h)) (fun n h => ht n (.inr h))]
theorem sat_congr (p : Fm) : ∀ {s s' : ℕ → O} {t t' : ℕ → K}, (∀ n < p.bd, s n = s' n) →
    (∀ n < p.bd, t n = t' n) → (S.sat s t p ↔ S.sat s' t' p) := by
  induction p with
  | lt a b => intro s s' t t' hs ht; simp only [Fm.bd, lt_max_iff] at hs ht
              rw [sat_lt, sat_lt, tm_congr a (fun n h => hs n (.inl h)) (fun n h => ht n (.inl h)),
                tm_congr b (fun n h => hs n (.inr h)) (fun n h => ht n (.inr h))]
  | eq a b => intro s s' t t' hs ht; simp only [Fm.bd, lt_max_iff] at hs ht
              rw [sat_eq, sat_eq, tm_congr a (fun n h => hs n (.inl h)) (fun n h => ht n (.inl h)),
                tm_congr b (fun n h => hs n (.inr h)) (fun n h => ht n (.inr h))]
  | mem a X => intro s s' t t' hs ht; simp only [Fm.bd, lt_max_iff] at hs ht
               rw [sat_mem, sat_mem, tm_congr a (fun n h => hs n (.inl h)) (fun n h => ht n (.inl h)),
                 ht X (.inr (Nat.lt_succ_self X))]
  | ceq X Y => intro s s' t t' hs ht; simp only [Fm.bd, lt_max_iff] at ht
               rw [sat_ceq, sat_ceq, ht X (.inl (Nat.lt_succ_self X)), ht Y (.inr (Nat.lt_succ_self Y))]
  | bot => intro s s' t t' _ _; simp
  | imp p q hp hq =>
    intro s s' t t' hs ht; simp only [Fm.bd, lt_max_iff] at hs ht
    rw [sat_imp, sat_imp, hp (fun n h => hs n (.inl h)) (fun n h => ht n (.inl h)),
      hq (fun n h => hs n (.inr h)) (fun n h => ht n (.inr h))]
  | allO p hp =>
    intro s s' t t' hs ht; rw [sat_allO, sat_allO]
    exact forall_congr' fun x => hp (scons_congr hs x) ht
  | allC p hp =>
    intro s s' t t' hs ht; rw [sat_allC, sat_allC]
    exact forall_congr' fun x => hp hs (scons_congr ht x)
theorem sat_allsO (n : ℕ) : ∀ (p : Fm) (s : ℕ → O) (t : ℕ → K), S.sat s t (p.allsO n) ↔
    ∀ s' : ℕ → O, (∀ i, s' (i+n) = s i) → S.sat s' t p := by
  induction n with
  | zero => intro p s t
            exact ⟨fun h s' e => (show s' = s from funext e) ▸ h, fun h => h s fun _ => rfl⟩
  | succ n ih =>
    intro p s t
    rw [Fm.allsO, ih]
    simp only [sat_allO]
    constructor
    · intro h s' e
      rw [← scons_eta s']; exact h _ (fun i => e i) _
    · intro h s' e x
      exact h _ fun i => e i
theorem sat_allsC (n : ℕ) : ∀ (p : Fm) (s : ℕ → O) (t : ℕ → K), S.sat s t (p.allsC n) ↔
    ∀ t' : ℕ → K, (∀ i, t' (i+n) = t i) → S.sat s t' p := by
  induction n with
  | zero => intro p s t
            exact ⟨fun h s' e => (show s' = t from funext e) ▸ h, fun h => h t fun _ => rfl⟩
  | succ n ih =>
    intro p s t
    rw [Fm.allsC, ih]
    simp only [sat_allC]
    constructor
    · intro h s' e
      rw [← scons_eta s']; exact h _ (fun i => e i) _
    · intro h s' e x
      exact h _ fun i => e i
/-- `b` values followed by `s` -/
theorem ex_patch {α : Type u} (s s' : ℕ → α) (b : ℕ) :
    ∃ r : ℕ → α, (∀ i, r (i+b) = s i) ∧ ∀ n < b, r n = s' n :=
  ⟨fun n => if n < b then s' n else s (n-b), fun i => by simp, fun n h => by simp [h]⟩
/-- the closure says that the formula holds for all values of its variables -/
theorem sat_close (p : Fm) (s : ℕ → O) (t : ℕ → K) :
    S.sat s t p.close ↔ ∀ s' t', S.sat s' t' p := by
  rw [Fm.close, sat_allsO]
  simp only [sat_allsC]
  constructor
  · intro h s' t'
    obtain ⟨r, h1, h2⟩ := ex_patch s s' p.bd
    obtain ⟨q, h3, h4⟩ := ex_patch t t' p.bd
    exact (sat_congr p h2 h4).1 (h r h1 q h3)
  · exact fun h s' _ t' _ => h s' t'
end
section
variable {M : Type u} {E : M → M → Prop}
theorem ssat_congr (p : SFm) : ∀ {s s' : ℕ → M}, (∀ n < p.bd, s n = s' n) →
    (p.sat E s ↔ p.sat E s') := by
  induction p with
  | mem a b => intro s s' hs; simp only [SFm.bd, lt_max_iff] at hs
               rw [SFm.sat_mem, SFm.sat_mem, hs a (.inl (Nat.lt_succ_self a)), hs b (.inr (Nat.lt_succ_self b))]
  | eq a b => intro s s' hs; simp only [SFm.bd, lt_max_iff] at hs
              rw [SFm.sat_eq, SFm.sat_eq, hs a (.inl (Nat.lt_succ_self a)), hs b (.inr (Nat.lt_succ_self b))]
  | bot => intro s s' _; simp
  | imp p q hp hq =>
    intro s s' hs; simp only [SFm.bd, lt_max_iff] at hs
    rw [SFm.sat_imp, SFm.sat_imp, hp (fun n h => hs n (.inl h)), hq (fun n h => hs n (.inr h))]
  | all p hp =>
    intro s s' hs; rw [SFm.sat_all, SFm.sat_all]
    exact forall_congr' fun x => hp (scons_congr hs x)
theorem ssat_alls (n : ℕ) : ∀ (p : SFm) (s : ℕ → M), (p.alls n).sat E s ↔
    ∀ s' : ℕ → M, (∀ i, s' (i+n) = s i) → p.sat E s' := by
  induction n with
  | zero => intro p s
            exact ⟨fun h s' e => (show s' = s from funext e) ▸ h, fun h => h s fun _ => rfl⟩
  | succ n ih =>
    intro p s
    rw [SFm.alls, ih]
    simp only [SFm.sat_all]
    constructor
    · intro h s' e
      rw [← scons_eta s']; exact h _ (fun i => e i) _
    · intro h s' e x
      exact h _ fun i => e i
theorem ssat_close (p : SFm) (s : ℕ → M) : p.close.sat E s ↔ ∀ s', p.sat E s' := by
  rw [SFm.close, ssat_alls]
  constructor
  · intro h s'
    obtain ⟨r, h1, h2⟩ := ex_patch s s' p.bd
    exact (ssat_congr p h2).1 (h r h1)
  · exact fun h s' _ => h s'
end

/-! ### Languages -/
instance : Countable LIA.Symbols := by
  let c : LIA.Symbols → ℕ
    | .inl ⟨_, .add⟩ => 0
    | .inl ⟨_, .mul⟩ => 1
    | .inl ⟨_, .val⟩ => 2
    | .inr ⟨_, .cls⟩ => 3
    | .inr ⟨_, .lt⟩ => 4
    | .inr ⟨_, .mem⟩ => 5
  refine Function.Injective.countable (f := c) ?_
  rintro (⟨_, _ | _ | _⟩ | ⟨_, _ | _ | _⟩) (⟨_, _ | _ | _⟩ | ⟨_, _ | _ | _⟩) h <;>
    first | rfl | exact absurd h (by decide)
instance : Countable LZF.Symbols := by
  refine Function.Injective.countable (f := fun _ => 0) ?_
  rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩) (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩) _; rfl

/-! ### Translation to Mathlib formulas -/

/-! ### Realization -/
section
variable {M : Type w} [LIA.Structure M]
abbrev Cls (x : M) : Prop := Structure.RelMap (L := LIA) IARel.cls ![x]
/-- `M` is `S` with its two sorts put together -/
structure Presents {O K : Type u} (S : Str O K) (i : O → M) (j : K → M) : Prop where
  i_inj : Function.Injective i
  j_inj : Function.Injective j
  ordI : ∀ a, ¬ Cls (i a)
  clsJ : ∀ X, Cls (j X)
  ordS : ∀ x : M, ¬ Cls x → ∃ a, i a = x
  clsS : ∀ x : M, Cls x → ∃ X, j X = x
  add : ∀ a b, Structure.funMap (L := LIA) IAFun.add ![i a, i b] = i (S.add a b)
  mul : ∀ a b, Structure.funMap (L := LIA) IAFun.mul ![i a, i b] = i (S.mul a b)
  val : ∀ X, Structure.funMap (L := LIA) IAFun.val ![j X] = i (S.val X)
  lt : ∀ a b, Structure.RelMap (L := LIA) IARel.lt ![i a, i b] ↔ S.lt a b
  mem : ∀ a X, Structure.RelMap (L := LIA) IARel.mem ![i a, j X] ↔ S.mem a X

theorem cons1 {α β : Type*} (f : α → β) (a : α) : (fun k => f (![a] k)) = ![f a] := by
  funext k; fin_cases k; rfl
theorem cons2 {α β : Type*} (f : α → β) (a b : α) : (fun k => f (![a, b] k)) = ![f a, f b] := by
  funext k; fin_cases k <;> rfl
theorem re_cls {n} (v : Empty → M) (xs : Fin n → M) (a) :
    (isCls a).Realize v xs ↔ Cls (a.realize (Sum.elim v xs)) := by
  simp only [isCls, BoundedFormula.Realize]; rw [cons1 (fun a : LIA.Term _ => a.realize _)]

variable {O K : Type u} {S : Str O K} {i : O → M} {j : K → M} (P : Presents S i j)
include P
theorem re_tm {n} (f g : ℕ → Fin n) (v : Empty → M) (xs : Fin n → M) (s : ℕ → O) (t : ℕ → K)
    (hs : ∀ k, xs (f k) = i (s k)) (ht : ∀ k, xs (g k) = j (t k)) (a : Tm) :
    (a.tr f g).realize (Sum.elim v xs) = i (S.tm s t a) := by
  induction a with
  | var k => exact hs k
  | val X =>
    simp only [Tm.tr, Term.realize, tm_val]; rw [cons1 (fun a : LIA.Term _ => a.realize _)]
    rw [← P.val, ← ht X]; rfl
  | add a b ha hb =>
    simp only [Tm.tr, Term.realize, tm_add]; rw [cons2 (fun a : LIA.Term _ => a.realize _), ha, hb, P.add]
  | mul a b ha hb =>
    simp only [Tm.tr, Term.realize, tm_mul]; rw [cons2 (fun a : LIA.Term _ => a.realize _), ha, hb, P.mul]
omit P in
theorem push_spec {α : Type u} {n} {f : ℕ → Fin n} {xs : Fin n → M} {c : α → M} {s : ℕ → α}
    (h : ∀ k, xs (f k) = c (s k)) (x : α) :
    ∀ k, (Fin.snoc xs (c x) : Fin (n+1) → M) (push f k) = c (scons x s k) := by
  intro k; cases k with
  | zero => exact Fin.snoc_last (α := fun _ => M) _ _
  | succ k => exact (Fin.snoc_castSucc (α := fun _ => M) _ _ _).trans (h k)
omit P in
theorem keep_spec {α : Type u} {n} {f : ℕ → Fin n} {xs : Fin n → M} {c : α → M} {s : ℕ → α}
    (h : ∀ k, xs (f k) = c (s k)) (x : M) :
    ∀ k, (Fin.snoc xs x : Fin (n+1) → M) (keep f k) = c (s k) :=
  fun k => (Fin.snoc_castSucc (α := fun _ => M) _ _ _).trans (h k)
theorem re_fm (p : Fm) : ∀ {n} (f g : ℕ → Fin n) (v : Empty → M) (xs : Fin n → M) (s : ℕ → O)
    (t : ℕ → K), (∀ k, xs (f k) = i (s k)) → (∀ k, xs (g k) = j (t k)) →
    ((p.tr f g).Realize v xs ↔ S.sat s t p) := by
  induction p with
  | lt a b =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize]
    rw [cons2 (fun a : LIA.Term _ => a.realize _), re_tm P f g v xs s t hs ht, re_tm P f g v xs s t hs ht,
      P.lt, sat_lt]
  | eq a b =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize]
    rw [re_tm P f g v xs s t hs ht, re_tm P f g v xs s t hs ht, sat_eq, P.i_inj.eq_iff]
  | mem a X =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize]
    rw [cons2 (fun a : LIA.Term _ => a.realize _), re_tm P f g v xs s t hs ht,
      show (vr (g X) : LIA.Term (Empty ⊕ Fin n)).realize (Sum.elim v xs) = j (t X) from ht X, P.mem, sat_mem]
  | ceq X Y =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize]
    rw [show (vr (g X) : LIA.Term (Empty ⊕ Fin n)).realize (Sum.elim v xs) = j (t X) from ht X,
      show (vr (g Y) : LIA.Term (Empty ⊕ Fin n)).realize (Sum.elim v xs) = j (t Y) from ht Y,
      P.j_inj.eq_iff, sat_ceq]
  | bot => intro n f g v xs s t hs ht; simp only [Fm.tr, BoundedFormula.Realize, sat_bot]
  | imp p q hp hq =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize, sat_imp]
    rw [hp f g v xs s t hs ht, hq f g v xs s t hs ht]
  | allO p hp =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize, sat_allO, re_cls]
    have e : ∀ x : M, (vr (Fin.last n) : LIA.Term (Empty ⊕ Fin (n+1))).realize
        (Sum.elim v (Fin.snoc xs x : Fin (n+1) → M)) = x := fun x => Fin.snoc_last (α := fun _ => M) _ _
    simp only [e]
    constructor
    · exact fun h a => (hp _ _ v _ _ _ (push_spec hs a) (keep_spec ht _)).1 (h (i a) (P.ordI a))
    · intro h x hx
      obtain ⟨a, rfl⟩ := P.ordS x hx
      exact (hp _ _ v _ _ _ (push_spec hs a) (keep_spec ht _)).2 (h a)
  | allC p hp =>
    intro n f g v xs s t hs ht
    simp only [Fm.tr, BoundedFormula.Realize, sat_allC, re_cls]
    have e : ∀ x : M, (vr (Fin.last n) : LIA.Term (Empty ⊕ Fin (n+1))).realize
        (Sum.elim v (Fin.snoc xs x : Fin (n+1) → M)) = x := fun x => Fin.snoc_last (α := fun _ => M) _ _
    simp only [e]
    constructor
    · exact fun h a => (hp _ _ v _ _ _ (keep_spec hs _) (push_spec ht a)).1 (h (j a) (P.clsJ a))
    · intro h x hx
      obtain ⟨a, rfl⟩ := P.clsS x hx
      exact (hp _ _ v _ _ _ (keep_spec hs _) (push_spec ht a)).2 (h a)
/-- **Adequacy**: a sentence holds in `M` exactly if the formula holds in `S`
for all values of its variables. -/
theorem re_sentence [Nonempty O] [Nonempty K] (p : Fm) :
    M ⊨ p.sentence ↔ ∀ s t, S.sat s t p := by
  simp only [Fm.sentence, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty O›
    obtain ⟨X⟩ := ‹Nonempty K›
    have := h (i a) (P.ordI a) (j X) (P.clsJ X)
    exact (sat_close p (fun _ => a) (fun _ => X)).1
      ((re_fm P _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)).1 this)
  · intro h x hx y hy
    obtain ⟨a, rfl⟩ := P.ordS x hx
    obtain ⟨X, rfl⟩ := P.clsS y hy
    exact (re_fm P _ _ _ _ _ (fun _ => a) (fun _ => X) (fun _ => rfl) (fun _ => rfl)).2
      ((sat_close p _ _).2 h)
theorem presents_sorts [Nonempty O] [Nonempty K] {σ} (h : SortAx σ) : M ⊨ σ := by
  obtain ⟨a⟩ := ‹Nonempty O›
  obtain ⟨X⟩ := ‹Nonempty K›
  cases h with
  | ord =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls]
    exact fun h => P.ordI a (h (i a))
  | cls =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls]
    exact fun h => h (j X) (P.clsJ X)
  | add =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls, Term.realize]
    intro x y hx hy
    rw [cons2 (fun a : LIA.Term _ => a.realize _)]
    obtain ⟨a, rfl⟩ := P.ordS x hx
    obtain ⟨b, rfl⟩ := P.ordS y hy
    exact fun h => P.ordI _ ((P.add a b) ▸ h)
  | mul =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls, Term.realize]
    intro x y hx hy
    rw [cons2 (fun a : LIA.Term _ => a.realize _)]
    obtain ⟨a, rfl⟩ := P.ordS x hx
    obtain ⟨b, rfl⟩ := P.ordS y hy
    exact fun h => P.ordI _ ((P.mul a b) ▸ h)
  | val =>
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls, Term.realize]
    intro x hx
    rw [cons1 (fun a : LIA.Term _ => a.realize _)]
    obtain ⟨X, rfl⟩ := P.clsS x hx
    exact fun h => P.ordI _ ((P.val X) ▸ h)
theorem presents_models [Nonempty O] [Nonempty K] {A : Fm → Prop} (h : S.Models A) : M ⊨ Th A := by
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with hσ | ⟨φ, hφ, rfl⟩
  · exact presents_sorts P hσ
  · exact (re_sentence P φ).2 (h φ hφ)
end

/-- Every model of the sort axioms presents a two-sorted structure. -/
theorem ex_presents {M : Type u} [LIA.Structure M] (h : ∀ σ, SortAx σ → M ⊨ σ) :
    ∃ (O K : Type u) (_ : Nonempty O) (_ : Nonempty K) (S : Str O K) (i : O → M) (j : K → M),
      Presents S i j := by
  classical
  have h1 := h _ .ord
  have h2 := h _ .cls
  have h3 := h _ .add
  have h4 := h _ .mul
  have h5 := h _ .val
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, re_cls, Term.realize] at h1 h2 h3 h4 h5
  have h3' : ∀ x y : M, ¬ Cls x → ¬ Cls y → ¬ Cls (Structure.funMap (L := LIA) IAFun.add ![x, y]) := by
    intro x y hx hy; have := h3 x y hx hy
    rwa [cons2 (fun a : LIA.Term _ => a.realize _)] at this
  have h4' : ∀ x y : M, ¬ Cls x → ¬ Cls y → ¬ Cls (Structure.funMap (L := LIA) IAFun.mul ![x, y]) := by
    intro x y hx hy; have := h4 x y hx hy
    rwa [cons2 (fun a : LIA.Term _ => a.realize _)] at this
  have h5' : ∀ x : M, Cls x → ¬ Cls (Structure.funMap (L := LIA) IAFun.val ![x]) := by
    intro x hx; have := h5 x hx
    rwa [cons1 (fun a : LIA.Term _ => a.realize _)] at this
  have n1 : ∃ x : M, ¬ Cls x := by by_contra hh; push Not at hh; exact h1 fun x => hh x
  have n2 : ∃ x : M, Cls x := by by_contra hh; push Not at hh; exact h2 fun x => hh x
  refine ⟨{x : M // ¬ Cls x}, {x : M // Cls x}, ⟨⟨_, n1.choose_spec⟩⟩, ⟨⟨_, n2.choose_spec⟩⟩,
    { lt := fun a b => Structure.RelMap (L := LIA) IARel.lt ![a.1, b.1]
      mem := fun a X => Structure.RelMap (L := LIA) IARel.mem ![a.1, X.1]
      add := fun a b => ⟨_, h3' a.1 b.1 a.2 b.2⟩
      mul := fun a b => ⟨_, h4' a.1 b.1 a.2 b.2⟩
      val := fun X => ⟨_, h5' X.1 X.2⟩ }, Subtype.val, Subtype.val, ?_⟩
  exact ⟨Subtype.val_injective, Subtype.val_injective, fun a => a.2, fun a => a.2,
    fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- A two-sorted structure as a one-sorted one. -/
def Joined {O K : Type u} (_ : Str O K) : Type u := O ⊕ K
def joinedFun {O K : Type u} (S : Str O K) : {n : ℕ} → IAFun n → (Fin n → O ⊕ K) → O ⊕ K
  | _, .add, x => match x 0, x 1 with | .inl a, .inl b => .inl (S.add a b) | y, _ => y
  | _, .mul, x => match x 0, x 1 with | .inl a, .inl b => .inl (S.mul a b) | y, _ => y
  | _, .val, x => match x 0 with | .inr X => .inl (S.val X) | y => y
def joinedRel {O K : Type u} (S : Str O K) : {n : ℕ} → IARel n → (Fin n → O ⊕ K) → Prop
  | _, .cls, x => ∃ X, x 0 = .inr X
  | _, .lt, x => ∃ a b, x 0 = .inl a ∧ x 1 = .inl b ∧ S.lt a b
  | _, .mem, x => ∃ a X, x 0 = .inl a ∧ x 1 = .inr X ∧ S.mem a X
instance {O K : Type u} (S : Str O K) : LIA.Structure (Joined S) where
  funMap f x := joinedFun S f x
  RelMap r x := joinedRel S r x
theorem joined_presents {O K : Type u} (S : Str O K) :
    Presents S (M := Joined S) Sum.inl Sum.inr := by
  refine ⟨Sum.inl_injective, Sum.inr_injective, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, ?_, ?_⟩
  · rintro a ⟨X, h⟩; cases h
  · exact fun X => ⟨X, rfl⟩
  · rintro (a | X) h
    · exact ⟨a, rfl⟩
    · exact absurd ⟨X, rfl⟩ h
  · rintro (a | X) ⟨Y, h⟩
    · cases h
    · exact ⟨X, rfl⟩
  · intro a b
    constructor
    · rintro ⟨_, _, h, h', hh⟩; cases h; cases h'; exact hh
    · exact fun h => ⟨a, b, rfl, rfl, h⟩
  · intro a b
    constructor
    · rintro ⟨_, _, h, h', hh⟩; cases h; cases h'; exact hh
    · exact fun h => ⟨a, b, rfl, rfl, h⟩

section
variable {M : Type w} [LZF.Structure M]
abbrev ZMem (x y : M) : Prop := Structure.RelMap (L := LZF) ZFRel.mem ![x, y]
theorem re_sfm (p : SFm) : ∀ {n} (f : ℕ → Fin n) (v : Empty → M) (xs : Fin n → M) (s : ℕ → M),
    (∀ k, xs (f k) = s k) → ((p.tr f).Realize v xs ↔ p.sat ZMem s) := by
  induction p with
  | mem a b =>
    intro n f v xs s hs
    simp only [SFm.tr, BoundedFormula.Realize]
    rw [cons2 (fun a : LZF.Term _ => a.realize _), SFm.sat_mem, ← hs a, ← hs b]; rfl
  | eq a b =>
    intro n f v xs s hs
    simp only [SFm.tr, BoundedFormula.Realize]
    rw [SFm.sat_eq, ← hs a, ← hs b]; rfl
  | bot => intro n f v xs s hs; simp only [SFm.tr, BoundedFormula.Realize, SFm.sat_bot]
  | imp p q hp hq =>
    intro n f v xs s hs
    simp only [SFm.tr, BoundedFormula.Realize, SFm.sat_imp]
    rw [hp f v xs s hs, hq f v xs s hs]
  | all p hp =>
    intro n f v xs s hs
    simp only [SFm.tr, BoundedFormula.Realize, SFm.sat_all]
    refine forall_congr' fun x => hp _ v _ _ fun k => ?_
    cases k with
    | zero => exact Fin.snoc_last (α := fun _ => M) _ _
    | succ k => exact (Fin.snoc_castSucc (α := fun _ => M) _ _ _).trans (hs k)
theorem re_ssentence [Nonempty M] (p : SFm) : M ⊨ p.sentence ↔ ∀ s, p.sat ZMem (M := M) s := by
  simp only [SFm.sentence, Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty M›
    exact (ssat_close p (fun _ => a)).1 ((re_sfm _ _ _ _ _ fun _ => rfl).1 (h a))
  · exact fun h x => (re_sfm _ _ _ _ (fun _ => x) fun _ => rfl).2 ((ssat_close p _).2 h)
end
/-- a set with a binary relation as a structure -/
def Rel2 {M : Type u} (_ : M → M → Prop) : Type u := M
instance {M : Type u} (E : M → M → Prop) : LZF.Structure (Rel2 E) where
  funMap f _ := f.elim
  RelMap r x := match r, x with | .mem, x => E (x 0) (x 1)
theorem zmem_rel2 {M : Type u} (E : M → M → Prop) : ZMem (M := Rel2 E) = E := rfl

/-! ### Provability -/
theorem proves_of {L : Language.{0,0}} [Countable L.Symbols] {T : L.Theory} {σ : L.Sentence}
    (h : ∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ T → M ⊨ σ) : Proves T σ := by
  by_contra hh
  obtain ⟨D⟩ := Ground.completeness hh
  have hD := D.is_model
  rw [Theory.model_insert_iff] at hD
  exact Sentence.realize_not D |>.1 hD.1 (h D hD.2)
theorem proves_sound {L : Language.{0,0}} {T : L.Theory} {σ : L.Sentence} (h : Proves T σ)
    (M : Type w) [L.Structure M] [Nonempty M] (hM : M ⊨ T) : M ⊨ σ := by
  by_contra hh
  have : M ⊨ insert σ.not T := (Theory.model_insert_iff).2 ⟨(Sentence.realize_not M).2 hh, hM⟩
  exact Ground.soundness (Theory.Model.isSatisfiable M) h
/-- `A` proves `φ` if `φ` holds in every two-sorted model of `A`. -/
theorem th_proves {A : Fm → Prop} {φ : Fm}
    (h : ∀ (O K : Type) (_ : Nonempty O) (_ : Nonempty K) (S : Str O K), S.Models A →
      ∀ s t, S.sat s t φ) : Proves (Th A) φ.sentence := by
  refine proves_of fun M _ _ hM => ?_
  obtain ⟨O, K, h1, h2, S, i, j, P⟩ := ex_presents (M := M) fun σ hσ =>
    hM.realize_of_mem σ (.inl hσ)
  exact (re_sentence P φ).2 (h O K h1 h2 S fun ψ hψ =>
    (re_sentence P ψ).1 (hM.realize_of_mem _ (.inr ⟨ψ, hψ, rfl⟩)))
theorem th_consistent {A : Fm → Prop} {O K : Type u} [Nonempty O] [Nonempty K] (S : Str O K)
    (h : S.Models A) : Ground.Consistent (Th A) := by
  have := presents_models (joined_presents S) h
  have : Nonempty (Joined S) := ⟨.inl (Classical.arbitrary O)⟩
  exact Ground.soundness (Theory.Model.isSatisfiable (Joined S))
theorem th_model {A : Fm → Prop} (h : Ground.Consistent (Th A)) :
    ∃ (O K : Type) (_ : Nonempty O) (_ : Nonempty K) (S : Str O K), S.Models A := by
  obtain ⟨D⟩ := Ground.completeness h
  obtain ⟨O, K, h1, h2, S, i, j, P⟩ := ex_presents (M := D) fun σ hσ =>
    D.is_model.realize_of_mem σ (.inl hσ)
  exact ⟨O, K, h1, h2, S, fun ψ hψ =>
    (re_sentence P ψ).1 (D.is_model.realize_of_mem _ (.inr ⟨ψ, hψ, rfl⟩))⟩
end InfArith
