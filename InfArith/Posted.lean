import InfArith.Definitions
import InfArith.Intended

/-!
# The posted versions fail

* Commutative `+` and `×` with the posted recursion clauses are inconsistent.
* Pairing with the plain least limit is not one-to-one.
-/
namespace InfArith
universe u
namespace Ax
open Fm
local notation "o" => Tm.var
end Ax

section
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : OrdModel S] (P : S.Models PostedAx)
local infixl:65 " ⊞ " => Str.add S
local infixl:70 " ⊠ " => Str.mul S
include M P
theorem p_addz (a : O) : a ⊞ zer S = a := by
  have := M.neK; have h := P _ .addZero (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.addZero, sat_allO, sat_imp, sat_isZero, isZero_zer, sat_eq, tm_var, tm_add,
    scons_zero, scons_one] at h
  exact h a _ rfl
theorem p_adds (a b : O) : a ⊞ sc S b = sc S (a ⊞ b) := by
  have := M.neK; have h := P _ .addSucc (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.addSucc, sat_allO, sat_imp, sat_isSucc, isSucc_sc, tm_var, tm_add,
    scons_zero, scons_one, scons_two] at h
  exact h a b _ rfl
theorem p_addc (a b : O) : a ⊞ b = b ⊞ a := by
  have := M.neK; have h := P _ .addComm (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.addComm, sat_allO, sat_eq, tm_var, tm_add, scons_zero, scons_one] at h
  exact h a b
theorem p_mulz (a : O) : a ⊠ zer S = zer S := by
  have := M.neK; have h := P _ .mulZero (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulZero, sat_allO, sat_imp, sat_isZero, isZero_zer, sat_eq, tm_var, tm_mul,
    scons_zero, scons_one] at h
  exact h a _ rfl
theorem p_muls (a b : O) : a ⊠ sc S b = a ⊞ (a ⊠ b) := by
  have := M.neK; have h := P _ .mulSucc (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulSucc', sat_allO, sat_imp, sat_isSucc, isSucc_sc, sat_eq, tm_var, tm_add, tm_mul,
    scons_zero, scons_one, scons_two] at h
  exact h a b _ rfl
theorem p_mulc (a b : O) : a ⊠ b = b ⊠ a := by
  have := M.neK; have h := P _ .mulComm (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulComm, sat_allO, sat_eq, tm_var, tm_mul, scons_zero, scons_one] at h
  exact h a b
theorem p_addl {a l : O} (ha : S.IsLim a) (hl : S.IsLim l) (h : l ≤ a) :
    (∀ x, x < l → a ⊞ x ≤ a ⊞ l) ∧ ∀ x, (∀ y, y < l → a ⊞ y ≤ x) → a ⊞ l ≤ x := by
  have := M.neK; have h' := P _ .addLim (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.addLim', sat_allO, sat_imp, sat_isLim, sat_and, sat_neg, sat_lt, tm_var, tm_add,
    scons_zero, scons_one, scons_two, scons_three, M.lt_iff, not_lt] at h'
  exact h' a l ha hl h
theorem p_mull {a l : O} (ha : S.IsLim a) (hl : S.IsLim l) (h : l ≤ a) :
    (∀ x, x < l → a ⊠ x ≤ a ⊠ l) ∧ ∀ x, (∀ y, y < l → a ⊠ y ≤ x) → a ⊠ l ≤ x := by
  have := M.neK; have h' := P _ .mulLim (fun _ => a) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulLim', sat_allO, sat_imp, sat_isLim, sat_and, sat_neg, sat_lt, tm_var, tm_mul,
    scons_zero, scons_one, scons_two, scons_three, M.lt_iff, not_lt] at h'
  exact h' a l ha hl h

theorem p_add_lt {a : O} (ha : S.IsLim a) {b c : O} (h : b < c) (hc : c ≤ a) : a ⊞ b < a ⊞ c := by
  refine ind3 S (P := fun c => ∀ b, b < c → c ≤ a → a ⊞ b < a ⊞ c) (by dfn) ?_ ?_ ?_ c b h hc
  · intro b h; exact absurd h (not_lt.2 (zer_le S b))
  · intro x ih b hb hx
    rw [p_adds P, lt_sc_iff]
    rcases (lt_sc_iff.1 hb).lt_or_eq with h | rfl
    · exact (ih b h ((lt_sc S x).le.trans hx)).le
    · exact le_rfl
  · intro l hl ih b hb hx
    have h1 := (isLim_iff.1 hl).2 b hb
    exact (lt_sc S _).trans_le (p_adds P a b ▸ (p_addl P ha hl hx).1 _ h1)
theorem p_om {a : O} (ha : S.IsLim a) : S.IsLim (a ⊞ om S) ∧ a < a ⊞ om S := by
  have h0 := om_le S ha
  have hlt : a < a ⊞ om S := by simpa [p_addz P] using p_add_lt P ha (zer_lt_om S) h0
  refine ⟨isLim_iff.2 ⟨(zer_le S a).trans_lt hlt, fun r hr => ?_⟩, hlt⟩
  have : ∃ y, y < om S ∧ r < a ⊞ y := by
    by_contra h; push Not at h
    exact absurd ((p_addl P ha (om_lim S) h0).2 r h) (not_le.2 hr)
  obtain ⟨y, hy, hry⟩ := this
  exact (sc_le hry).trans_lt (p_add_lt P ha hy h0)
/-- `ω × n` is `0` or a limit -/
theorem p_mul_fin {n : O} (hn : n < om S) : n = zer S ∨ S.IsLim (om S ⊠ n) := by
  refine indω S (P := fun n => n = zer S ∨ S.IsLim (om S ⊠ n)) (by dfn) (.inl rfl) ?_ n hn
  intro x _ h
  right
  rw [p_muls P, p_addc P]
  rcases h with rfl | h
  · rw [p_mulz P, p_addc P, p_addz P]; exact om_lim S
  · exact (p_om P h).1
theorem p_lim_mul {a : O} (ha : S.IsLim a) (hmon : ∀ n, n < om S → a ⊠ n < a ⊠ sc S n) :
    S.IsLim (a ⊠ om S) := by
  refine isLim_iff.2 ⟨?_, fun r hr => ?_⟩
  · refine lt_of_lt_of_le ?_ ((p_mull P ha (om_lim S) (om_le S ha)).1 _ (sc_lt_om S (zer_lt_om S)))
    simpa [p_mulz P] using hmon _ (zer_lt_om S)
  · have : ∃ y, y < om S ∧ r < a ⊠ y := by
      by_contra h; push Not at h
      exact absurd ((p_mull P ha (om_lim S) (om_le S ha)).2 r h) (not_le.2 hr)
    obtain ⟨y, hy, hry⟩ := this
    exact ((sc_le hry).trans_lt (hmon y hy)).trans_le
      ((p_mull P ha (om_lim S) (om_le S ha)).1 _ (sc_lt_om S hy))
/-- `(X + Y) + ω = X + (Y + ω)` when `Y` is `0` or a limit and `Y + ω ≤ X` -/
theorem p_assoc {X Y : O} (hX : S.IsLim X) (hY : Y = zer S ∨ S.IsLim Y) (hle : Y ⊞ om S ≤ X) :
    (X ⊞ Y) ⊞ om S = X ⊞ (Y ⊞ om S) := by
  rcases hY with rfl | hY
  · rw [p_addz P, p_addc P (zer S), p_addz P]
  have hYo := p_om P hY
  have hYX : Y ≤ X := hYo.2.le.trans hle
  have fin : ∀ k, k < om S → X ⊞ (Y ⊞ k) = (X ⊞ Y) ⊞ k := fun k hk =>
    indω S (P := fun k => X ⊞ (Y ⊞ k) = (X ⊞ Y) ⊞ k) (by dfn) (by rw [p_addz P, p_addz P])
      (fun x _ h => by rw [p_adds P, p_adds P, p_adds P, h]) k hk
  have hXY : S.IsLim (X ⊞ Y) := by
    refine isLim_iff.2 ⟨?_, fun r hr => ?_⟩
    · have := p_add_lt P hX (isLim_iff.1 hY).1 hYX
      exact (zer_le S _).trans_lt this
    · have : ∃ y, y < Y ∧ r < X ⊞ y := by
        by_contra h; push Not at h
        exact absurd ((p_addl P hX hY hYX).2 r h) (not_le.2 hr)
      obtain ⟨y, hy, hry⟩ := this
      exact (sc_le hry).trans_lt (p_add_lt P hX hy hYX)
  apply le_antisymm
  · refine (p_addl P hXY (om_lim S) (om_le S hXY)).2 _ fun k hk => ?_
    rw [← fin k hk]
    exact (p_add_lt P hX (p_add_lt P hY hk (om_le S hY)) hle).le
  · refine (p_addl P hX hYo.1 hle).2 _ fun y hy => ?_
    have : ∃ k, k < om S ∧ y ≤ Y ⊞ k := by
      by_contra h; push Not at h
      exact absurd ((p_addl P hY (om_lim S) (om_le S hY)).2 y fun k hk => (h k hk).le) (not_le.2 hy)
    obtain ⟨k, hk, hyk⟩ := this
    have h1 : X ⊞ y ≤ X ⊞ (Y ⊞ k) := by
      rcases hyk.lt_or_eq with h | rfl
      · exact (p_add_lt P hX h ((p_add_lt P hY hk (om_le S hY)).le.trans hle)).le
      · exact le_rfl
    exact h1.trans (fin k hk ▸ (p_addl P hXY (om_lim S) (om_le S hXY)).1 k hk)

/-- **The posted commutative arithmetic has no model.** -/
theorem posted_false : False := by
  have lo := om_lim S
  have mon0 : ∀ n, n < om S → om S ⊠ n < om S ⊠ sc S n := by
    intro n hn
    rw [p_muls P, p_addc P]
    rcases p_mul_fin P hn with rfl | h
    · rw [p_mulz P, p_addc P, p_addz P]; exact zer_lt_om S
    · exact (p_om P h).2
  have lA : S.IsLim (om S ⊠ om S) := p_lim_mul P lo mon0
  have hoA : om S ≤ om S ⊠ om S := om_le S lA
  generalize hA : om S ⊠ om S = A at lA hoA
  -- `A × n` for finite `n`
  have finA : ∀ n, n < om S → n = zer S ∨ (S.IsLim (A ⊠ n) ∧ A ≤ A ⊠ n ∧ A ⊠ n < A ⊠ sc S n) := by
    refine indω S (P := fun n => n = zer S ∨ (S.IsLim (A ⊠ n) ∧ A ≤ A ⊠ n ∧ A ⊠ n < A ⊠ sc S n))
      (by dfn) (.inl rfl) ?_
    have step : ∀ Z, S.IsLim Z → A ≤ Z → S.IsLim (A ⊞ Z) ∧ A ≤ A ⊞ Z ∧ A ⊞ Z < A ⊞ (A ⊞ Z) := by
      intro Z hZ hAZ
      have g : ∀ W, S.IsLim W → A ≤ W → S.IsLim (W ⊞ A) ∧ W < W ⊞ A := by
        intro W hW hAW
        have l1 : W < W ⊞ A := by simpa [p_addz P] using p_add_lt P hW (isLim_iff.1 lA).1 hAW
        refine ⟨isLim_iff.2 ⟨(zer_le S W).trans_lt l1, fun r hr => ?_⟩, l1⟩
        have : ∃ y, y < A ∧ r < W ⊞ y := by
          by_contra h; push Not at h
          exact absurd ((p_addl P hW lA hAW).2 r h) (not_le.2 hr)
        obtain ⟨y, hy, hry⟩ := this
        exact (sc_le hry).trans_lt (p_add_lt P hW hy hAW)
      have g1 := g Z hZ hAZ
      have g2 := g _ g1.1 (hAZ.trans g1.2.le)
      rw [p_addc P A Z, p_addc P A]
      exact ⟨g1.1, hAZ.trans g1.2.le, g2.2⟩
    intro x _ h
    right
    rw [p_muls P A (sc S x), p_muls P A x]
    rcases h with rfl | ⟨h1, h2, _⟩
    · have l1 : A < A ⊞ A := by simpa [p_addz P] using p_add_lt P lA (isLim_iff.1 lA).1 le_rfl
      rw [p_mulz P, p_addz P]; exact ⟨lA, le_rfl, l1⟩
    · exact step _ h1 h2
  have monA : ∀ n, n < om S → A ⊠ n < A ⊠ sc S n := by
    intro n hn
    rcases finA n hn with rfl | h
    · rw [p_muls P, p_mulz P, p_addz P]; exact (isLim_iff.1 lA).1
    · exact h.2.2
  have lB : S.IsLim (A ⊠ om S) := p_lim_mul P lA monA
  have hAB : A ≤ A ⊠ om S := by
    have := (p_mull P lA lo hoA).1 _ (sc_lt_om S (zer_lt_om S))
    rwa [p_muls P, p_mulz P, p_addz P] at this
  generalize hB : A ⊠ om S = B at lB hAB
  -- the two computations
  have c1 : sc S A ⊠ sc S (om S) = sc S ((B ⊞ om S) ⊞ A) := by
    rw [p_muls P, p_mulc P (sc S A), p_muls P, p_mulc P (om S) A, hB, p_addc P (om S) B,
      p_addc P (sc S A), p_adds P]
  have c2 : sc S (om S) ⊠ sc S A = sc S ((B ⊞ A) ⊞ om S) := by
    rw [p_muls P, p_mulc P (sc S (om S)) A, p_muls P, hB, p_addc P A B, p_addc P (sc S (om S)), p_adds P]
  have eq : (B ⊞ om S) ⊞ A = (B ⊞ A) ⊞ om S := sc_inj (S := S) (c1.symm.trans ((p_mulc P _ _).trans c2))
  have lBA : S.IsLim (B ⊞ A) := by
    refine isLim_iff.2 ⟨(zer_le S _).trans_lt (p_add_lt P lB (isLim_iff.1 lA).1 hAB), fun r hr => ?_⟩
    have : ∃ y, y < A ∧ r < B ⊞ y := by
      by_contra h; push Not at h
      exact absurd ((p_addl P lB lA hAB).2 r h) (not_le.2 hr)
    obtain ⟨y, hy, hry⟩ := this
    exact (sc_le hry).trans_lt (p_add_lt P lB hy hAB)
  have right : B ⊞ A < (B ⊞ A) ⊞ om S := (p_om P lBA).2
  -- the left side is at most `B + A`
  have below : ∀ n, n < om S → om S ⊠ n < A := fun n hn =>
    (mon0 n hn).trans_le (hA ▸ (p_mull P lo lo le_rfl).1 _ (sc_lt_om S hn))
  have abs : ∀ n, n < om S → (B ⊞ om S) ⊞ (om S ⊠ n) = B ⊞ (om S ⊠ sc S n) := by
    refine indω S (P := fun n => (B ⊞ om S) ⊞ (om S ⊠ n) = B ⊞ (om S ⊠ sc S n)) (by dfn) ?_ ?_
    · rw [p_mulz P, p_addz P, p_muls P, p_mulz P, p_addz P]
    · intro n hn h
      have e : ∀ m, om S ⊠ sc S m = (om S ⊠ m) ⊞ om S := fun m => by rw [p_muls P, p_addc P]
      have h1 : om S ⊠ sc S n ≤ A := (below _ (sc_lt_om S hn)).le
      have h2 : om S ⊠ sc S (sc S n) ≤ A := (below _ (sc_lt_om S (sc_lt_om S hn))).le
      have hlim : ∀ m, m < om S → om S ⊠ m = zer S ∨ S.IsLim (om S ⊠ m) := fun m hm =>
        (p_mul_fin P hm).imp_left fun h => by rw [h, p_mulz P]
      rw [e n, ← p_assoc P (p_om P lB).1 (hlim n hn), h, e (sc S n), ← p_assoc P lB (hlim _ (sc_lt_om S hn))]
      · rw [← e]; exact h2.trans hAB
      · rw [← e]; exact h1.trans (hAB.trans (p_om P lB).2.le)
  have left : (B ⊞ om S) ⊞ A ≤ B ⊞ A := by
    refine (p_addl P (p_om P lB).1 lA (hAB.trans (p_om P lB).2.le)).2 _ fun y hy => ?_
    have : ∃ n, n < om S ∧ y < om S ⊠ n := by
      by_contra h; push Not at h
      exact absurd ((p_mull P lo lo le_rfl).2 y h) (not_le.2 (hA ▸ hy))
    obtain ⟨n, hn, hyn⟩ := this
    refine (p_add_lt P (p_om P lB).1 hyn ((below n hn).le.trans (hAB.trans (p_om P lB).2.le))).le.trans ?_
    rw [abs n hn]
    exact (p_add_lt P lB (below _ (sc_lt_om S hn)) hAB).le
  exact absurd (left.trans_lt right) (eq ▸ lt_irrefl _)
end

/-! ### Pairing with the least limit -/
open Ordinal in
/-- With the plain least limit, `⟨0,1⟩ = ⟨ω,0⟩ = ω²`. -/
theorem plain_collision (v : Set Ordinal.{0} → Ordinal.{0}) :
    (ordStr v).PlainPair (ω * ω) 0 1 ∧ (ordStr v).PlainPair (ω * ω) ω 0 := by
  have hl : ∀ {m : Position.Ord}, (ordStr v).IsLim m ↔ Order.IsSuccLimit m := ord_lim (v := v)
  constructor
  · refine ⟨ω, ⟨hl.2 isSuccLimit_omega0, omega0_pos, one_lt_omega0⟩, fun m hm => ?_, ?_⟩
    · exact not_lt.2 (omega0_le_of_isSuccLimit (hl.1 hm.1))
    · change ω * ω = ω * ω * 1 + ω * 0
      simp
  · refine ⟨ω + ω, ⟨hl.2 (isSuccLimit_add ω isSuccLimit_omega0), ?_, ?_⟩, fun m hm => ?_, ?_⟩
    · change ω < ω + ω; exact lt_add_of_pos_right _ omega0_pos
    · change 0 < ω + ω; exact omega0_pos.trans_le le_self_add
    · have h1 : ω < m := hm.2.1
      refine not_lt.2 ((isNormal_add_right ω).le_iff_forall_le isSuccLimit_omega0 |>.2 fun a ha => ?_)
      obtain ⟨n, rfl⟩ := lt_omega0.1 ha
      induction n with
      | zero => simpa using h1.le
      | succ n ih =>
        have h2 := ih (natCast_lt_omega0 n)
        have h3 : ω + (n:Ordinal) < m := lt_of_le_of_ne h2 fun e => by
          cases n with
          | zero => simp at e; exact h1.ne e
          | succ n =>
            have := hl.1 hm.1
            rw [← e, Nat.cast_succ, ← add_assoc] at this
            exact Order.not_isSuccLimit_succ _ this
        rw [Nat.cast_succ, ← add_assoc]
        exact Order.succ_le_of_lt h3
    · change ω * ω = (ω + ω) * (ω + ω) * 0 + (ω + ω) * ω
      rw [mul_zero, zero_add]
      have h2 : (ω + ω : Position.Ord) = ω * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
      rw [h2, mul_assoc, show (2 : Position.Ord) * ω = ω from mod_cast natCast_mul_omega0 (n := 2) (by norm_num)]
end InfArith
