import InfArith.Redundant
import Mathlib.Data.Nat.Bitwise

/-! # On finite numbers, membership is Ackermann's -/
namespace InfArith
universe u
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : CoreModel S]

variable (S) in
/-- the finite ordinals `0, S(0), S(S(0)), …` -/
noncomputable def fin [OrdModel S] : ℕ → O
  | 0 => zer S
  | n+1 => sc S (fin n)
include M
theorem fin_mono : StrictMono (fin S) := strictMono_nat_of_lt_succ fun n => lt_sc S _
theorem lt_fin {n : ℕ} : ∀ {x : O}, x < fin S n → ∃ m < n, x = fin S m := by
  induction n with
  | zero => intro x h; exact absurd h (not_lt_zer x)
  | succ n ih =>
    intro x h
    rcases (lt_sc_iff.1 h).lt_or_eq with h | h
    · obtain ⟨m, hm, e⟩ := ih h; exact ⟨m, by omega, e⟩
    · exact ⟨n, by omega, h⟩
theorem fin_lt_om (n : ℕ) : fin S n < om S := by
  induction n with
  | zero => exact zer_lt_om S
  | succ n ih => exact sc_lt_om S ih
/-- `x` has the elements coded by `n` -/
def Codes (x : O) (n : ℕ) : Prop := ∀ y, S.E y x ↔ ∃ j, y = fin S j ∧ n.testBit j = true
omit M in
theorem dfn_fin_or [OrdModel S] (p : ℕ → Prop) (k : ℕ) :
    Dfn S (fun s _ => ∃ j < k, s 0 = fin S j ∧ p j) := by
  induction k with
  | zero => exact (Dfn.const False).congr fun s t => by simp
  | succ k ih =>
    refine (Dfn.or ih (Dfn.and (Dfn.eq (DfO.var 0) (DfO.const (fin S k))) (Dfn.const (p k)))).congr
      fun s t => ⟨?_, ?_⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact .inl ⟨j, hj, h⟩
      · exact .inr h
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
theorem ex_code (n : ℕ) : ∃ x, Codes (S := S) x n := by
  obtain ⟨x, hx⟩ := set_ex (S := S) (P := fun y => ∃ j < n, y = fin S j ∧ n.testBit j = true) (dfn_fin_or (fun j => n.testBit j = true) n)
    ⟨fin S n, by rintro y ⟨j, hj, rfl, _⟩; exact fin_mono hj⟩
  refine ⟨x, fun y => (hx y).trans ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h, h'⟩ => ⟨j, ?_, h, h'⟩⟩⟩
  exact (Nat.lt_two_pow_self).trans_le (Nat.ge_two_pow_of_testBit h')
theorem ax_val4 (h4 : ∀ s t, S.sat s t Ax.valuation4) {X Y : K} {l y : O} (hX : S.IsNum X l)
    (hY : S.IsNum Y l) (hf : l < om S) (hy : y < l) (h0 : S.Bit0 X y) (h1 : S.Bit1 Y y)
    (h : ∀ z, y < z → (S.Bit1 X z ↔ S.Bit1 Y z)) : S.val X < S.val Y := by
  have := h4 (fun _ => l) (fun _ => X)
  simp only [Ax.valuation4, sat_allC, sat_allO, sat_imp, sat_isNum, sat_lt, sat_iff, sat_bit0,
    sat_bit1, sat_isLim, tm_var, tm_val, scons_zero, scons_one, scons_two, M.lt_iff] at this
  exact this X Y l y hX hY (fun z hz => hf.trans_le (om_le S hz)) hy h0 h1 h
/-- numerical order of codes is ordinal order -/
theorem code_lt (h4 : ∀ s t, S.sat s t Ax.valuation4) {x y : O} {m n : ℕ}
    (hx : Codes (S := S) x m) (hy : Codes (S := S) y n) (h : m < n) : x < y := by
  -- the highest differing digit
  have ex : ∃ i, m.testBit i = false ∧ n.testBit i = true ∧ ∀ j, i < j → m.testBit j = n.testBit j := by
    obtain ⟨i, h1, h2⟩ := Nat.exists_most_significant_bit (fun e => h.ne (Nat.xor_eq_zero_iff.1 e))
    rw [Nat.testBit_xor] at h1
    have h3 : ∀ j, i < j → m.testBit j = n.testBit j := fun j hj => by
      have := h2 j hj; rw [Nat.testBit_xor] at this
      revert this; cases m.testBit j <;> cases n.testBit j <;> simp
    cases hm : m.testBit i <;> cases hn : n.testBit i <;> rw [hm, hn] at h1
    · exact absurd h1 (by decide)
    · exact ⟨i, hm, hn, h3⟩
    · exact absurd (Nat.lt_of_testBit i hn hm fun j hj => (h3 j hj).symm) (not_lt.2 h.le)
    · exact absurd h1 (by decide)
  obtain ⟨i, hm, hn, hh⟩ := ex
  obtain ⟨X, l, hX, rfl⟩ := ax_total (S := S) x
  obtain ⟨Y, k, hY, rfl⟩ := ax_total (S := S) y
  have lX := len_E hX
  have lY := len_E hY
  have key : l ≤ k := lX.2 k fun z hz => by
    obtain ⟨j, rfl, hj⟩ := (hx z).1 hz
    rcases lt_or_ge i j with hij | hij
    · exact lY.1 _ ((hy _).2 ⟨j, rfl, hh j hij ▸ hj⟩)
    · exact lt_of_le_of_lt (fin_mono.monotone hij) (lY.1 _ ((hy _).2 ⟨i, rfl, hn⟩))
  rcases key.lt_or_eq with h | rfl
  · exact ax_val3 hX hY h
  · have hi : fin S i < l := lY.1 _ ((hy _).2 ⟨i, rfl, hn⟩)
    have b0 : ¬ S.Bit1 X (fin S i) := fun hb => by
      obtain ⟨j, e, hj⟩ := (hx _).1 ((E_val hX _).2 hb)
      rw [← fin_mono.injective e, hm] at hj; exact Bool.noConfusion hj
    have hfin : l ≤ fin S n := lY.2 _ fun z hz => by
      obtain ⟨j, rfl, hj⟩ := (hy z).1 hz
      exact fin_mono ((Nat.lt_two_pow_self).trans_le (Nat.ge_two_pow_of_testBit hj))
    refine ax_val4 h4 hX hY (hfin.trans_lt (fin_lt_om n)) hi
      (((isNum_iff.1 hX).2.1 _ hi).1.resolve_right b0) ((E_val hY _).1 ((hy _).2 ⟨i, rfl, hn⟩)) ?_
    intro z hz
    rw [← E_val hX, ← E_val hY, hx z, hy z]
    refine exists_congr fun j => and_congr_right fun e => ?_
    subst e; rw [hh j (fin_mono.lt_iff_lt.1 hz)]
/-- anything below a code is a code -/
theorem below_code {x y : O} {n : ℕ} (hy : Codes (S := S) y n) (h : x < y) :
    ∃ m, Codes (S := S) x m := by
  classical
  obtain ⟨l, hl⟩ := ex_lenE (S := S) x
  obtain ⟨k, hk⟩ := ex_lenE (S := S) y
  have hlk : l ≤ k := not_lt.1 fun h' => absurd (h.trans (lt_of_len hk hl h')) (lt_irrefl _)
  have hkn : k ≤ fin S n := hk.2 _ fun z hz => by
    obtain ⟨j, rfl, hj⟩ := (hy z).1 hz
    exact fin_mono ((Nat.lt_two_pow_self).trans_le (Nat.ge_two_pow_of_testBit hj))
  refine ⟨Nat.ofBits (fun i : Fin n => decide (S.E (fin S i) x)), fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := lt_fin ((hl.1 z hz).trans_le (hlk.trans hkn))
    exact ⟨j, rfl, by rw [Nat.testBit_ofBits_lt _ _ hj]; simpa using hz⟩
  · rintro ⟨j, rfl, hj⟩
    by_cases h : j < n
    · rw [Nat.testBit_ofBits_lt _ _ h] at hj; simpa using hj
    · rw [Nat.testBit_ofBits_ge _ _ (not_lt.1 h)] at hj; exact Bool.noConfusion hj
/-- The set coded by `n` is the `n`-th ordinal. -/
theorem code_eq (h4 : ∀ s t, S.sat s t Ax.valuation4) (n : ℕ) :
    ∀ {x : O}, Codes (S := S) x n → x = fin S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    apply le_antisymm
    · refine not_lt.1 fun h => ?_
      obtain ⟨m, hm⟩ := below_code hx h
      rcases lt_trichotomy m n with h' | rfl | h'
      · exact absurd (fin_mono.injective (ih m h' hm)) h'.ne'
      · have : fin S m = x := E_ext fun z => (hm z).trans (hx z).symm
        exact absurd h (this ▸ lt_irrefl _)
      · exact absurd (h.trans (code_lt h4 hx hm h')) (lt_irrefl _)
    · refine not_lt.1 fun h => ?_
      obtain ⟨m, hm, e⟩ := lt_fin h
      obtain ⟨y, hy⟩ := ex_code (S := S) m
      have := code_lt h4 hy hx hm
      rw [ih m hm hy, e] at this
      exact absurd this (lt_irrefl _)
/-- **Agreement with Ackermann.** -/
theorem ackermann (h4 : ∀ s t, S.sat s t Ax.valuation4) (j n : ℕ) :
    S.E (fin S j) (fin S n) ↔ n.testBit j = true := by
  obtain ⟨x, hx⟩ := ex_code (S := S) n
  rw [← code_eq h4 n hx, hx]
  exact ⟨fun ⟨i, e, h⟩ => fin_mono.injective e ▸ h, fun h => ⟨j, rfl, h⟩⟩
end InfArith
