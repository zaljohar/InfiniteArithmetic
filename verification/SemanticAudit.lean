import InfArith

/-! # Semantic audits S1–S5 and S7: machine-checked readings of the formal objects -/
namespace InfArith.Audit
universe u
variable {O K : Type u} (S : Str O K) (s : ℕ → O) (t : ℕ → K)
open Ground

/-! ## S1 and S2: every axiom of IA says what the document says
`<`, `+`, `×`, `ε`, `v` are `S.lt`, `S.add`, `S.mul`, `S.mem`, `S.val`. -/
local infix:50 " ≺ " => Str.lt S
example : S.sat s t Ax.irrefl ↔ ∀ x, ¬ x ≺ x := by simp [Ax.irrefl]
example : S.sat s t Ax.trans ↔ ∀ x y z, x ≺ y → y ≺ z → x ≺ z := by simp [Ax.trans]
example : S.sat s t Ax.connected ↔ ∀ x y, x ≠ y → x ≺ y ∨ y ≺ x := by simp [Ax.connected]
example : S.sat s t Ax.noLargest ↔ ∀ x, ∃ y, x ≺ y := by simp [Ax.noLargest]
example : S.sat s t Ax.infinity ↔ ∃ l, (∃ k, k ≺ l) ∧ ∀ r, r ≺ l → ∃ q, r ≺ q ∧ q ≺ l := by
  simp [Ax.infinity, Str.IsLim]
example (φ : Fm) : S.sat s t (Ax.wellFounded φ) ↔ ((∃ x, S.sat (scons x s) t φ) →
    ∃ x, S.sat (scons x s) t φ ∧ ∀ y, S.sat (scons y s) t φ → ¬ y ≺ x) := by
  simp only [Ax.wellFounded, sat_imp, sat_exO, sat_and, sat_allO, sat_neg, sat_lt, tm_var,
    scons_zero, scons_one, sat_ren, scons_up]; rfl
/-- in the one-one condition, `φ` is applied to `(a,b)` and `(c,d)` -/
example (φ ψ : Fm) : S.sat s t (Ax.replacement φ ψ) ↔
    ((∀ x, S.sat (scons x s) t ψ → ∃ y, y ≺ s 0 ∧ S.sat (scons x (scons y s)) t φ) ∧
     (∀ a b c d, S.sat (scons a (scons b s)) t φ → S.sat (scons c (scons d s)) t φ → (a = c ↔ b = d)) →
     ∃ k, ∀ x, S.sat (scons x s) t ψ → x ≺ k) := by
  have h1 : ∀ x y, scons y (scons x s) ∘
      (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+2) = scons x (scons y s) := by
    intro x y; funext n; rcases n with _ | _ | n <;> rfl
  have h2 : ∀ a b c d, scons d (scons c (scons b (scons a s))) ∘
      (fun n => match n with | 0 => 3 | 1 => 2 | n+2 => n+4) = scons a (scons b s) := by
    intro a b c d; funext n; rcases n with _ | _ | n <;> rfl
  have h3 : ∀ a b c d, scons d (scons c (scons b (scons a s))) ∘
      (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+4) = scons c (scons d s) := by
    intro a b c d; funext n; rcases n with _ | _ | n <;> rfl
  simp only [Ax.replacement, sat_imp, sat_exO, sat_and, sat_allO, sat_iff, sat_lt, sat_eq, tm_var,
    sat_ren, scons_up, scons_zero, scons_one, scons_two, scons_three]
  constructor
  · rintro h ⟨a, b⟩
    refine h ⟨fun x hx => ?_, fun a' b' c d k k' => ?_⟩
    · obtain ⟨y, hy, hh⟩ := a x hx
      exact ⟨y, hy, by convert hh using 1 <;> first | exact h1 x y | exact (h1 x y).symm | rfl⟩
    · exact b a' b' c d (by convert k using 1 <;> first | exact h2 a' b' c d | exact (h2 a' b' c d).symm | rfl) (by convert k' using 1 <;> first | exact h3 a' b' c d | exact (h3 a' b' c d).symm | rfl)
  · rintro h ⟨a, b⟩
    refine h ⟨fun x hx => ?_, fun a' b' c d k k' => ?_⟩
    · obtain ⟨y, hy, hh⟩ := a x hx
      exact ⟨y, hy, by convert hh using 1 <;> first | exact h1 x y | exact (h1 x y).symm | rfl⟩
    · exact b a' b' c d (by convert k using 1 <;> first | exact h2 a' b' c d | exact (h2 a' b' c d).symm | rfl) (by convert k' using 1 <;> first | exact h3 a' b' c d | exact (h3 a' b' c d).symm | rfl)
example : S.sat s t Ax.addZero ↔ ∀ a z, S.IsZero z → S.add a z = a := by simp [Ax.addZero]
example : S.sat s t Ax.addSucc ↔ ∀ a b b', S.IsSucc b b' → S.IsSucc (S.add a b) (S.add a b') := by
  simp [Ax.addSucc]
example : S.sat s t Ax.addLim ↔ ∀ a l, S.IsLim l → (∀ α, α ≺ l → ¬ S.add a l ≺ S.add a α) ∧
    ∀ x, (∀ α, α ≺ l → ¬ x ≺ S.add a α) → ¬ x ≺ S.add a l := by simp [Ax.addLim]
example : S.sat s t Ax.mulZero ↔ ∀ a z, S.IsZero z → S.mul a z = z := by simp [Ax.mulZero]
example : S.sat s t Ax.mulSucc ↔ ∀ a b b', S.IsSucc b b' → S.mul a b' = S.add (S.mul a b) a := by
  simp [Ax.mulSucc]
example : S.sat s t Ax.mulLim ↔ ∀ a l, S.IsLim l → (∀ α, α ≺ l → ¬ S.mul a l ≺ S.mul a α) ∧
    ∀ x, (∀ α, α ≺ l → ¬ x ≺ S.mul a α) → ¬ x ≺ S.mul a l := by simp [Ax.mulLim]
example : S.sat s t Ax.extensionality ↔ ∀ X Y, (∀ x, S.mem x X ↔ S.mem x Y) → X = Y := by
  simp [Ax.extensionality]
/-- the new class is not available to `φ` -/
example (φ : Fm) : S.sat s t (Ax.comprehension φ) ↔ ∃ X, ∀ y, S.mem y X ↔ S.sat (scons y s) t φ := by
  simp only [Ax.comprehension, sat_exC, sat_allO, sat_iff, sat_mem, sat_ren, tm_var, scons_zero]; rfl
example : S.sat s t Ax.uniqueness ↔ ∀ X Y l m, S.IsNum X l → S.IsNum Y m → S.val X = S.val Y → X = Y := by
  simp [Ax.uniqueness]
example : S.sat s t Ax.totality ↔ ∀ x, ∃ X l, S.IsNum X l ∧ S.val X = x := by simp [Ax.totality]
example : S.sat s t Ax.valuation2 ↔ ∀ X l y, S.IsNum X l → S.Bit1 X y → y ≺ S.val X := by
  simp [Ax.valuation2]
example : S.sat s t Ax.valuation3 ↔ ∀ X Y l m, S.IsNum X l → S.IsNum Y m → l ≺ m → S.val X ≺ S.val Y := by
  simp [Ax.valuation3]
example : S.sat s t Ax.valuation4 ↔ ∀ X Y l y, S.IsNum X l → S.IsNum Y l →
    (∀ z, S.IsLim z → l ≺ z) → y ≺ l → S.Bit0 X y → S.Bit1 Y y →
    (∀ z, y ≺ z → (S.Bit1 X z ↔ S.Bit1 Y z)) → S.val X ≺ S.val Y := by simp [Ax.valuation4]
example : S.sat s t Ax.successorCardinals ↔ ∀ x, ∃ k, x ≺ k ∧ S.IsCard k := by
  simp [Ax.successorCardinals]
/-- `y ∈ x`: some numeral has value `x` and digit `1` at `y` -/
example (y x : ℕ) : S.sat s t (F.e y x) ↔ ∃ X l, S.IsNum X l ∧ S.val X = s x ∧ S.Bit1 X (s y) := by
  simp [Str.E]

/-! ## S2 for ZFC, over an arbitrary relation `E` -/
section
variable {M : Type u} (E : M → M → Prop) (r : ℕ → M)
example : ZF.extensionality.sat E r ↔ ∀ x y, (∀ z, E z x ↔ E z y) → x = y := by simp [ZF.extensionality]
example : ZF.foundation.sat E r ↔ ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x := by
  simp [ZF.foundation]
example : ZF.pairing.sat E r ↔ ∀ a b, ∃ p, ∀ z, E z p ↔ z = a ∨ z = b := by simp [ZF.pairing]
example : ZF.union.sat E r ↔ ∀ x, ∃ u, ∀ y, E y u ↔ ∃ z, E z x ∧ E y z := by simp [ZF.union]
example : ZF.powerSet.sat E r ↔ ∀ x, ∃ p, ∀ y, E y p ↔ ∀ z, E z y → E z x := by simp [ZF.powerSet]
example : ZF.infinity.sat E r ↔ ∃ w, (∃ e, E e w ∧ ∀ z, ¬ E z e) ∧
    ∀ y, E y w → ∃ y', E y' w ∧ ∀ z, E z y' ↔ E z y ∨ z = y := by simp [ZF.infinity]
example (φ : SFm) : (ZF.separation φ).sat E r ↔
    ∀ x, ∃ y, ∀ z, E z y ↔ E z x ∧ φ.sat E (scons z (scons x r)) := by
  have h : ∀ x y z, scons z (scons y (scons x r)) ∘ ZF.sepRen = scons z (scons x r) := by
    intro x y z; funext n; cases n <;> rfl
  simp [ZF.separation, SFm.sat_ren, h]
example (φ : SFm) : (ZF.replacement φ).sat E r ↔
    ∀ x, (∀ u, E u x → ∀ w w', φ.sat E (scons u (scons w (scons x r))) →
        φ.sat E (scons u (scons w' (scons x r))) → w = w') →
      ∃ y, ∀ w, E w y ↔ ∃ u, E u x ∧ φ.sat E (scons u (scons w (scons x r))) := by
  have h1 : ∀ x u w w', scons w' (scons w (scons u (scons x r))) ∘ ZF.replRen1 =
      scons u (scons w (scons x r)) := by intro x u w w'; funext n; rcases n with _ | _ | n <;> rfl
  have h2 : ∀ x u w w', scons w' (scons w (scons u (scons x r))) ∘ ZF.replRen2 =
      scons u (scons w' (scons x r)) := by intro x u w w'; funext n; rcases n with _ | _ | n <;> rfl
  have h3 : ∀ x y w u, scons u (scons w (scons y (scons x r))) ∘ ZF.replRen3 =
      scons u (scons w (scons x r)) := by intro x y w u; funext n; rcases n with _ | _ | n <;> rfl
  simp [ZF.replacement, SFm.sat_ren, h1, h2, h3]
example : ZF.choice.sat E r ↔ ∀ x, ((∀ z, E z x → ∃ y, E y z) ∧
      ∀ z z', E z x → E z' x → (∃ y, E y z ∧ E y z') → z = z') →
    ∃ c, ∀ z, E z x → ∃ y, (E y z ∧ E y c) ∧ ∀ w, E w z ∧ E w c → w = y := by
  simp [ZF.choice]
end

/-! ## S3: the schemas have an instance for every formula, class quantifiers and
parameters included -/
example (φ ψ : Fm) : IA (Ax.wellFounded φ) ∧ IA (Ax.replacement φ ψ) ∧ IA (Ax.comprehension φ) :=
  ⟨.core (.base (.ord (.wellFounded φ))), .core (.base (.ord (.replacement φ ψ))),
    .core (.base (.ord (.comprehension φ)))⟩
example (φ : SFm) : ZFC (ZF.separation φ) ∧ ZFC (ZF.replacement φ) := ⟨.separation φ, .replacement φ⟩
/-- a comprehension instance with a class quantifier, a class parameter and an ordinal parameter -/
example : S.sat s t (Ax.comprehension (.allC (.imp (.mem (.var 1) 0) (.mem (.var 0) 1)))) ↔
    ∃ X, ∀ y, S.mem y X ↔ ∀ Y, S.mem (s 0) Y → S.mem y (t 0) := by simp [Ax.comprehension, Fm.ren, Tm.ren, up]

/-! ## S4: one structure throughout. The translation keeps `=`, connectives and
quantifiers over all ordinals, and reads `∈` as digit membership of the same model. -/
example (φ : SFm) : S.sat s t φ.interp ↔ φ.sat S.E s := sat_interp S φ s t
example (p q : SFm) (i j : ℕ) : (SFm.all p).interp = .allO p.interp ∧
    (SFm.imp p q).interp = .imp p.interp q.interp ∧ SFm.bot.interp = .bot ∧
    (SFm.eq i j).interp = .eq (.var i) (.var j) ∧ (SFm.mem i j).interp = F.e i j :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## S5: arithmetic and recursion. The operations of the intended model are the
ordinal sum and product of Mathlib, and the document's two sample values hold. -/
open Ordinal in
example : Intended.add 1 ω = ω ∧ Intended.add ω 1 ≠ ω ∧ Intended.mul 2 ω = ω ∧ Intended.mul ω 2 = ω + ω := by
  refine ⟨one_add_omega0, ?_, mod_cast natCast_mul_omega0 (n := 2) (by norm_num), ?_⟩
  · exact (lt_add_of_pos_right (ω : Ordinal.{0}) one_pos).ne'
  · change (ω : Ordinal.{0}) * 2 = _; rw [← one_add_one_eq_two, mul_add, mul_one]
/-- in the intended model `5 = {0, 2}`, since `5 = 101` in binary -/
example (j : ℕ) : Intended.E (fin Intended j) (fin Intended 5) ↔ j = 0 ∨ j = 2 := by
  rw [ackermann (intended_models _ .valuation4)]
  rcases j with _ | _ | _ | j
  · decide
  · decide
  · decide
  · simp only [Nat.testBit_eq_decide_div_mod_eq]
    have : 5 / 2 ^ (j+1+1+1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by norm_num : 5 < 2^3)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]

/-! ## S7: from sentences back to structures -/
/-- a sentence holds in the one-sorted version of `S` iff the formula holds in `S` for all values -/
example [Nonempty O] [Nonempty K] (φ : Fm) : Joined S ⊨ φ.sentence ↔ ∀ s t, S.sat s t φ :=
  re_sentence (joined_presents S) φ
example {M : Type u} [Nonempty M] (E : M → M → Prop) (φ : SFm) : Rel2 E ⊨ φ.sentence ↔ ∀ s, φ.sat E s :=
  have : Nonempty (Rel2 E) := ‹_›
  re_ssentence (M := Rel2 E) φ
/-- `Proves` is sound and complete -/
example (A : Fm → Prop) (φ : Fm) : Proves (Th A) φ.sentence ↔
    ∀ (O K : Type) (_ : Nonempty O) (_ : Nonempty K) (S : Str O K), S.Models A → ∀ s t, S.sat s t φ := by
  refine ⟨fun h O K _ _ S hS => ?_, th_proves⟩
  have : Nonempty (Joined S) := ⟨.inl (Classical.arbitrary O)⟩
  exact (re_sentence (joined_presents S) φ).1 (proves_sound h (Joined S) (presents_models (joined_presents S) hS))
end InfArith.Audit
