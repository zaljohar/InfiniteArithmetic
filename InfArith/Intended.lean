import InfArith.Definitions
import InfArith.Redundant
import InfArith.Position

/-! # The intended model: IA is satisfied by the ordinals and their classes -/
namespace InfArith
open Ordinal Set Position

variable {v : Set Ord → Ord}
instance : OrdModel (ordStr v) where
  lt_iff _ _ := Iff.rfl
  neO := ⟨0⟩
  neK := ⟨∅⟩
  ax := by
    intro φ h s t
    cases h with
    | irrefl => simp [Ax.irrefl, ordStr]
    | trans => simpa [Ax.trans, ordStr] using fun a b c => lt_trans
    | connected => simpa [Ax.connected, ordStr] using fun a b (h : ¬ a = b) => lt_or_gt_of_ne h
    | wellFounded φ =>
      simp only [Ax.wellFounded, sat_imp, sat_exO, sat_and, sat_allO, sat_neg, sat_lt, tm_var,
        scons_zero, scons_one, sat_ren, scons_up]
      rintro ⟨x, hx⟩
      obtain ⟨m, hm, h⟩ := wellFounded_lt.has_min {x | (ordStr v).sat (scons x s) t φ} ⟨x, hx⟩
      exact ⟨m, hm, fun y hy => h y hy⟩
    | noLargest =>
      simpa [Ax.noLargest, ordStr] using fun a : Ord => ⟨Order.succ a, Order.lt_succ a⟩
    | infinity =>
      simp only [Ax.infinity, sat_exO, sat_isLim, tm_var, scons_zero, Str.IsLim, ordStr]
      refine ⟨ω, ⟨0, omega0_pos⟩, fun r hr => ⟨Order.succ r, Order.lt_succ r, ?_⟩⟩
      exact isSuccLimit_omega0.succ_lt hr
    | replacement φ ψ =>
      simp only [Ax.replacement, sat_imp, sat_exO, sat_and, sat_allO, sat_iff, sat_lt, sat_eq, tm_var,
        sat_ren, scons_up, scons_zero, scons_one, scons_two, scons_three]
      rintro ⟨h1, h2⟩
      choose f hf using h1
      have sm : Small.{0} {x | (ordStr v).sat (scons x s) t ψ} := by
        refine small_of_injective (β := Iio (s 0)) (f := fun x => ⟨f x.1 x.2, (hf x.1 x.2).1⟩) ?_
        intro a b h
        have h' : f a.1 a.2 = f b.1 b.2 := congrArg Subtype.val h
        refine Subtype.ext ((h2 a.1 (f a.1 a.2) b.1 (f b.1 b.2) ?_ ?_).2 h')
        · convert (hf a.1 a.2).2 using 1
          funext n; rcases n with _ | _ | n <;> rfl
        · convert (hf b.1 b.2).2 using 1
          funext n; rcases n with _ | _ | n <;> rfl
      obtain ⟨k, hk⟩ := bddAbove_iff_small.2 sm
      exact ⟨Order.succ k, fun x hx => Order.lt_succ_of_le (hk hx)⟩
    | extensionality =>
      simpa [Ax.extensionality, ordStr] using fun a b (h : ∀ x, x ∈ a ↔ x ∈ b) => Set.ext h
    | comprehension φ =>
      simp only [Ax.comprehension, sat_exC, sat_allO, sat_iff, sat_mem, sat_ren, tm_var, scons_zero]
      exact ⟨{x | (ordStr v).sat (scons x s) t φ}, fun x => Iff.rfl⟩

theorem ord_zer : zer (ordStr v) = 0 := le_antisymm (zer_le (ordStr v) 0) (zero_le)
theorem ord_sc (x : Ord) : sc (ordStr v) x = Order.succ x :=
  le_antisymm (sc_le (Order.lt_succ x)) (Order.succ_le_of_lt (lt_sc (ordStr v) x))
theorem ord_lim {l : Ord} : (ordStr v).IsLim l ↔ Order.IsSuccLimit l := by
  rw [isLim_iff, ord_zer, Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  simp only [ord_sc, pos_iff_ne_zero]

theorem ord_least {f : Ord → Ord} (hf : Order.IsNormal f) {l : Ord} (hl : Order.IsSuccLimit l) :
    (∀ a, a < l → ¬ f l < f a) ∧ ∀ x, (∀ a, a < l → ¬ x < f a) → ¬ x < f l := by
  refine ⟨fun a h => not_lt.2 (hf.strictMono.monotone h.le), fun x h => not_lt.2 ?_⟩
  exact (hf.le_iff_forall_le hl).2 fun a ha => not_lt.1 (h a ha)
theorem isSucc_ord {x y : Ord} : (ordStr v).IsSucc x y ↔ y = Order.succ x := by
  rw [isSucc_sc, ord_sc]

instance : BaseModel (ordStr v) where
  arith := by
    intro φ h s t
    cases h with
    | ord h => exact OrdModel.ax _ h s t
    | addZero =>
      simp only [Ax.addZero, sat_allO, sat_imp, sat_isZero, isZero_zer, ord_zer, sat_eq, tm_var, tm_add,
        scons_zero, scons_one]
      rintro x y rfl; exact add_zero x
    | addSucc =>
      simp only [Ax.addSucc, sat_allO, sat_imp, sat_isSucc, isSucc_ord, tm_var, tm_add,
        scons_zero, scons_one, scons_two]
      rintro a x y rfl; exact (Order.succ_eq_add_one x ▸ (add_assoc a x 1).symm.trans (Order.succ_eq_add_one _).symm)
    | addLim =>
      simp only [Ax.addLim, sat_allO, sat_imp, sat_isLim, ord_lim, sat_and, sat_neg, sat_lt, tm_var,
        tm_add, scons_zero, scons_one, scons_two, scons_three]
      exact fun a l hl => ord_least (isNormal_add_right a) hl
    | mulZero =>
      simp only [Ax.mulZero, sat_allO, sat_imp, sat_isZero, isZero_zer, ord_zer, sat_eq, tm_var, tm_mul,
        scons_zero, scons_one]
      rintro x y rfl; exact mul_zero x
    | mulSucc =>
      simp only [Ax.mulSucc, sat_allO, sat_imp, sat_isSucc, isSucc_ord, sat_eq, tm_var, tm_add, tm_mul,
        scons_zero, scons_one, scons_two]
      rintro a x y rfl; exact mul_succ a x
    | mulLim =>
      simp only [Ax.mulLim, sat_allO, sat_imp, sat_isLim, ord_lim, sat_and, sat_neg, sat_lt, tm_var,
        tm_mul, scons_zero, scons_one, scons_two, scons_three]
      intro a l hl
      rcases eq_or_ne a 0 with rfl | ha
      · refine ⟨fun x _ => ?_, fun x _ => ?_⟩
        · change ¬ (0 * l < 0 * x); simp
        · change ¬ (x < 0 * l); simp
      · exact ord_least (isNormal_mul_right (pos_iff_ne_zero.2 ha)) hl

/-- the `1`-positions of a class -/
def ones (X : Set Ord) : Set Ord := {y | (ordStr fun _ => 0).Bit1 X y}
/-- the value of a class: the position of its set of `1`-positions -/
noncomputable def value (X : Set Ord) : Ord := posn (ones X)
/-- **the intended model** -/
noncomputable def Intended : Str Ord (Set Ord) := ordStr value

theorem len_isLen {P : Set Ord} {l : Ord} (h : IsLen (· ∈ P) l) : len P = l :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) h.1) (le_csInf ⟨l, h.1⟩ h.2)
theorem num_len {X : Set Ord} {l : Ord} (h : Intended.IsNum X l) : IsLen (· ∈ ones X) l :=
  (isNum_iff (S := ordStr value).1 h).2.2
theorem num_bdd {X : Set Ord} {l : Ord} (h : Intended.IsNum X l) : BddAbove (ones X) :=
  ⟨l, fun y hy => ((num_len h).1 y hy).le⟩

instance : CoreModel Intended where
  toBaseModel := inferInstanceAs (BaseModel (ordStr value))
  core := by
    intro φ h s t
    cases h with
    | base h => exact BaseModel.arith (S := ordStr value) _ h s t
    | uniqueness =>
      simp only [Ax.uniqueness, sat_allC, sat_allO, sat_imp, sat_isNum, sat_eq, sat_ceq, tm_var,
        tm_val, scons_zero, scons_one]
      intro X Y l m hX hY h
      have e := posn_inj (num_bdd hX) (num_bdd hY) h
      exact num_ext (S := ordStr value) hX hY fun y => Set.ext_iff.1 e y
    | totality =>
      simp only [Ax.totality, sat_allO, sat_exC, sat_exO, sat_and, sat_isNum, sat_eq, tm_var,
        tm_val, scons_zero, scons_one]
      intro x
      obtain ⟨P, hP, rfl⟩ := posn_surj x
      obtain ⟨X, hX⟩ : ∃ X l, Intended.IsNum X l ∧ ∀ y, Intended.Bit1 X y ↔ y ∈ P := by
        have d : Dfn (ordStr value) (fun s _ => s 0 ∈ P) :=
          Dfn.mem (S := ordStr value) (DfO.var 0) (DfK.const P)
        obtain ⟨k, hk⟩ := hP
        obtain ⟨l, hl⟩ := ex_len d ⟨Order.succ k, fun y hy => Order.lt_succ_of_le (hk hy)⟩
        obtain ⟨X, h⟩ := num_ex d hl
        exact ⟨X, l, h⟩
      obtain ⟨l, h1, h2⟩ := hX
      exact ⟨X, l, h1, congrArg posn (Set.ext h2)⟩
    | valuation3 =>
      simp only [Ax.valuation3, sat_allC, sat_allO, sat_imp, sat_isNum, sat_lt, tm_var,
        tm_val, scons_zero, scons_one]
      intro X Y l m hX hY h
      refine posn_len (num_bdd hX) (num_bdd hY) ?_
      rw [len_isLen (num_len hX), len_isLen (num_len hY)]; exact h

theorem intended_val4 (s t) : Intended.sat s t Ax.valuation4 := by
  simp only [Ax.valuation4, sat_allC, sat_allO, sat_imp, sat_isNum, sat_lt, sat_iff, sat_bit0,
    sat_bit1, sat_isLim, tm_var, tm_val, scons_zero, scons_one, scons_two]
  intro X Y l y hX hY fin hy h0 h1 hh
  obtain ⟨n, rfl⟩ := lt_omega0.1 (fin ω ((ord_lim (v := value)).2 isSuccLimit_omega0))
  refine posn_bin (num_len hX).1 (num_len hY).1 ?_ y ?_ h1 fun k hk => hh k hk
  · rw [len_isLen (num_len hX), len_isLen (num_len hY)]
  · intro h
    exact ((isNum_iff (S := ordStr value)).1 hX).2.1 y hy |>.2 ⟨h0, h⟩

/-- **IA has a model** -/
theorem intended_models : Intended.Models IA := by
  intro φ h s t
  cases h with
  | core h => exact CoreModel.core _ h s t
  | valuation2 => exact valuation2_holds s t
  | valuation4 => exact intended_val4 s t
  | successorCardinals => exact successorCardinals_holds s t
end InfArith
