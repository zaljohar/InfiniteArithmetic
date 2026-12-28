import InfArith.Order

/-! # Ordinal arithmetic in a model of the base axioms -/
namespace InfArith
universe u
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : BaseModel S]
local infixl:65 " ⊞ " => Str.add S
local infixl:70 " ⊠ " => Str.mul S

include M
theorem add_zer (a : O) : a ⊞ zer S = a := by
  have := M.neO; have := M.neK
  have := M.arith _ .addZero (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simp only [Ax.addZero, sat_allO, sat_imp, sat_isZero, sat_eq, tm_var, tm_add, scons_zero,
    scons_one, isZero_zer] at this
  exact this a _ rfl
theorem add_sc (a b : O) : a ⊞ sc S b = sc S (a ⊞ b) := by
  have := M.neO; have := M.neK
  have := M.arith _ .addSucc (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simp only [Ax.addSucc, sat_allO, sat_imp, sat_isSucc, tm_var, tm_add, scons_zero,
    scons_one, scons_two, isSucc_sc] at this
  exact this a b _ rfl
theorem add_lim (a : O) {l : O} (hl : S.IsLim l) :
    (∀ b, b < l → a ⊞ b ≤ a ⊞ l) ∧ ∀ x, (∀ b, b < l → a ⊞ b ≤ x) → a ⊞ l ≤ x := by
  have := M.neO; have := M.neK
  have := M.arith _ .addLim (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simp only [Ax.addLim, sat_allO, sat_imp, sat_isLim, sat_and, sat_neg, sat_lt, tm_var, tm_add,
    scons_zero, scons_one, scons_two, scons_three, M.lt_iff, not_lt] at this
  exact this a l hl
theorem mul_zer (a : O) : a ⊠ zer S = zer S := by
  have := M.neO; have := M.neK
  have := M.arith _ .mulZero (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulZero, sat_allO, sat_imp, sat_isZero, sat_eq, tm_var, tm_mul, scons_zero,
    scons_one, isZero_zer] at this
  exact this a _ rfl
theorem mul_sc (a b : O) : a ⊠ sc S b = (a ⊠ b) ⊞ a := by
  have := M.neO; have := M.neK
  have := M.arith _ .mulSucc (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulSucc, sat_allO, sat_imp, sat_isSucc, sat_eq, tm_var, tm_add, tm_mul, scons_zero,
    scons_one, scons_two, isSucc_sc] at this
  exact this a b _ rfl
theorem mul_lim (a : O) {l : O} (hl : S.IsLim l) :
    (∀ b, b < l → a ⊠ b ≤ a ⊠ l) ∧ ∀ x, (∀ b, b < l → a ⊠ b ≤ x) → a ⊠ l ≤ x := by
  have := M.neO; have := M.neK
  have := M.arith _ .mulLim (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simp only [Ax.mulLim, sat_allO, sat_imp, sat_isLim, sat_and, sat_neg, sat_lt, tm_var, tm_mul,
    scons_zero, scons_one, scons_two, scons_three, M.lt_iff, not_lt] at this
  exact this a l hl

theorem lim_sc {l r : O} (hl : S.IsLim l) (h : r < l) : sc S r < l := (isLim_iff.1 hl).2 r h
theorem not_lt_zer (x : O) : ¬ x < zer S := not_lt.2 (zer_le S x)

theorem add_lt (a : O) {b c : O} (h : b < c) : a ⊞ b < a ⊞ c := by
  refine ind3 S (P := fun c => ∀ b, b < c → a ⊞ b < a ⊞ c) (by dfn) ?_ ?_ ?_ c b h
  · intro b hb; exact absurd hb (not_lt_zer b)
  · intro x ih b hb
    rw [add_sc, lt_sc_iff]
    rcases (lt_sc_iff.1 hb).lt_or_eq with h | rfl
    · exact (ih b h).le
    · exact le_rfl
  · intro l hl _ b hb
    refine lt_of_lt_of_le ?_ ((add_lim a hl).1 _ (lim_sc hl hb))
    rw [add_sc]; exact lt_sc S _
theorem add_le (a : O) {b c : O} (h : b ≤ c) : a ⊞ b ≤ a ⊞ c := by
  rcases h.lt_or_eq with h | rfl
  · exact (add_lt a h).le
  · exact le_rfl
theorem add_lt_iff (a : O) {b c : O} : a ⊞ b < a ⊞ c ↔ b < c :=
  ⟨fun h => not_le.1 fun h' => absurd (add_le (S := S) a h') (not_le.2 h), add_lt a⟩
theorem add_cancel (a : O) {b c : O} (h : a ⊞ b = a ⊞ c) : b = c :=
  le_antisymm (not_lt.1 fun h' => (add_lt a h').ne' h) (not_lt.1 fun h' => (add_lt a h').ne h)
theorem le_add_right (a b : O) : a ≤ a ⊞ b := by
  have := add_le (S := S) a (zer_le S b); rwa [add_zer] at this
theorem le_add_left (a b : O) : b ≤ a ⊞ b := by
  refine ind S (P := fun b => b ≤ a ⊞ b) (by dfn) (fun x ih => ?_) b
  by_contra h
  exact absurd (lt_of_le_of_lt (ih _ (not_le.1 h)) (add_lt a (not_le.1 h))) (lt_irrefl _)
theorem zer_add (a : O) : zer S ⊞ a = a := by
  refine ind3 S (P := fun a => zer S ⊞ a = a) (by dfn) (add_zer _) ?_ ?_ a
  · intro x h; rw [add_sc, h]
  · intro l hl ih
    exact le_antisymm ((add_lim _ hl).2 _ fun b hb => by rw [ih b hb]; exact hb.le) (le_add_left _ _)
theorem add_mono_left {a a' : O} (h : a ≤ a') (b : O) : a ⊞ b ≤ a' ⊞ b := by
  refine ind3 S (P := fun b => a ⊞ b ≤ a' ⊞ b) (by dfn) ?_ ?_ ?_ b
  · rwa [add_zer, add_zer]
  · intro x hx
    rw [add_sc, add_sc, sc_le_iff, lt_sc_iff]; exact hx
  · intro l hl ih
    exact (add_lim a hl).2 _ fun b hb => (ih b hb).trans ((add_lim a' hl).1 b hb)
theorem sub {a c : O} (h : a ≤ c) : ∃ d, a ⊞ d = c := by
  obtain ⟨e, he, hl⟩ := least S (P := fun e => c < a ⊞ e) (by dfn)
    ⟨sc S c, lt_of_lt_of_le (lt_sc S c) (le_add_left _ _)⟩
  rcases cases3 (S := S) e with rfl | ⟨d, rfl⟩ | hlim
  · rw [add_zer] at he; exact absurd h (not_le.2 he)
  · refine ⟨d, le_antisymm (not_lt.1 fun h' => absurd (hl d h') (not_le.2 (lt_sc S d))) ?_⟩
    rw [add_sc, lt_sc_iff] at he; exact he
  · exact absurd ((add_lim a hlim).2 c fun b hb => not_lt.1 fun h' =>
      absurd (hl b h') (not_le.2 hb)) (not_le.2 he)

theorem one_mul' (a : O) : a ⊠ sc S (zer S) = a := by rw [mul_sc, mul_zer, zer_add]
theorem mul_lt {a : O} (ha : zer S < a) {b c : O} (h : b < c) : a ⊠ b < a ⊠ c := by
  have key : ∀ b, a ⊠ b < a ⊠ sc S b := fun b => by
    rw [mul_sc]; conv_lhs => rw [← add_zer (S := S) (a ⊠ b)]
    exact add_lt _ ha
  refine ind3 S (P := fun c => ∀ b, b < c → a ⊠ b < a ⊠ c) (by dfn) ?_ ?_ ?_ c b h
  · intro b hb; exact absurd hb (not_lt_zer b)
  · intro x ih b hb
    rcases (lt_sc_iff.1 hb).lt_or_eq with h | rfl
    · exact (ih b h).trans (key x)
    · exact key _
  · intro l hl _ b hb
    exact lt_of_lt_of_le (key b) ((mul_lim a hl).1 _ (lim_sc hl hb))
theorem mul_le {a b c : O} (h : b ≤ c) : a ⊠ b ≤ a ⊠ c := by
  rcases h.lt_or_eq with h | rfl
  · rcases (zer_le S a).lt_or_eq with ha | rfl
    · exact (mul_lt ha h).le
    · have : ∀ x, zer S ⊠ x = zer S := fun x => by
        refine ind3 S (P := fun x => zer S ⊠ x = zer S) (by dfn) (mul_zer _) ?_ ?_ x
        · intro x hx; rw [mul_sc, hx, add_zer]
        · intro l hl ih
          exact le_antisymm ((mul_lim _ hl).2 _ fun b hb => (ih b hb).le) (zer_le S _)
      rw [this, this]
  · exact le_rfl
theorem mul_mono_left {a a' : O} (h : a ≤ a') (b : O) : a ⊠ b ≤ a' ⊠ b := by
  refine ind3 S (P := fun b => a ⊠ b ≤ a' ⊠ b) (by dfn) ?_ ?_ ?_ b
  · rw [mul_zer, mul_zer]
  · intro x hx
    rw [mul_sc, mul_sc]
    exact (add_mono_left hx _).trans (add_le _ h)
  · intro l hl ih
    exact (mul_lim a hl).2 _ fun b hb => (ih b hb).trans ((mul_lim a' hl).1 b hb)
theorem mul_mono {a a' b b' : O} (h : a ≤ a') (h' : b ≤ b') : a ⊠ b ≤ a' ⊠ b' :=
  (mul_mono_left h b).trans (mul_le h')
theorem mul_cancel {a : O} (ha : zer S < a) {b c : O} (h : a ⊠ b = a ⊠ c) : b = c :=
  le_antisymm (not_lt.1 fun h' => (mul_lt ha h').ne' h) (not_lt.1 fun h' => (mul_lt ha h').ne h)
theorem le_mul_left {a : O} (ha : zer S < a) (b : O) : b ≤ a ⊠ b := by
  refine ind S (P := fun b => b ≤ a ⊠ b) (by dfn) (fun x ih => ?_) b
  by_contra h
  exact absurd (lt_of_le_of_lt (ih _ (not_le.1 h)) (mul_lt ha (not_le.1 h))) (lt_irrefl _)
theorem le_mul_right (a : O) {b : O} (hb : zer S < b) : a ≤ a ⊠ b := by
  have := mul_le (S := S) (a := a) (sc_le (S := S) hb); rwa [one_mul'] at this
/-- division with remainder: uniqueness -/
theorem div_unique {a b b' r r' : O} (hr : r < a) (hr' : r' < a)
    (h : (a ⊠ b) ⊞ r = (a ⊠ b') ⊞ r') : b = b' ∧ r = r' := by
  have key : ∀ {b b' r r' : O}, r < a → b < b' → (a ⊠ b) ⊞ r < (a ⊠ b') ⊞ r' := by
    intro b b' r r' hr hb
    refine lt_of_lt_of_le (add_lt _ hr) ?_
    rw [← mul_sc]
    exact (mul_le (sc_le hb)).trans (le_add_right _ _)
  rcases lt_trichotomy b b' with hb | rfl | hb
  · exact absurd h (key hr hb).ne
  · exact ⟨rfl, add_cancel _ h⟩
  · exact absurd h (key hr' hb).ne'

theorem add_om_lim (c : O) : S.IsLim (c ⊞ om S) := by
  refine isLim_iff.2 ⟨lt_of_lt_of_le (zer_lt_om S) (le_add_left _ _), fun r hr => ?_⟩
  by_contra h
  have h : ∀ n, n < om S → c ⊞ n ≤ r := by
    intro n hn
    refine not_lt.1 fun h' => h (lt_of_le_of_lt (sc_le h') (add_lt _ hn))
  exact absurd ((add_lim c (om_lim S)).2 r h) (not_le.2 hr)
theorem lt_add_om (c : O) : c < c ⊞ om S := by
  have := add_lt (S := S) c (zer_lt_om S); rwa [add_zer] at this
end InfArith
