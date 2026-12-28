import InfArith

/-! # Adversarial controls checked by Lean -/
namespace InfArith.Adversarial
open Ground FirstOrder Language

/-- the calculus does refute an inconsistent theory -/
example : ¬ Consistent ({BoundedFormula.falsum} : LIA.Theory) := fun h => h (refute_falsum rfl)
/-- IA does not prove falsity -/
theorem ia_not_bot : ¬ Proves (Th IA) Fm.bot.sentence := fun h => by
  have : Nonempty Position.Ord := ⟨0⟩
  have : Nonempty (Set Position.Ord) := ⟨∅⟩
  have : Nonempty (Joined Intended) := ⟨.inl (0 : Position.Ord)⟩
  have h2 := proves_sound h (Joined Intended) (presents_models (joined_presents Intended) intended_models)
  exact (sat_bot (S := Intended)).1 ((re_sentence (joined_presents Intended) .bot).1 h2 (fun _ => 0) (fun _ => ∅))
/-- IA proves no negation of a ZFC axiom, so the main theorem is not vacuous -/
theorem ia_not_neg (φ : SFm) (hφ : ZFC φ) : ¬ Proves (Th IA) φ.neg.interp.sentence := fun h => by
  have : Nonempty Position.Ord := ⟨0⟩
  have : Nonempty (Set Position.Ord) := ⟨∅⟩
  have : Nonempty (Joined Intended) := ⟨.inl (0 : Position.Ord)⟩
  have h2 := proves_sound h (Joined Intended) (presents_models (joined_presents Intended) intended_models)
  have h3 := (re_sentence (joined_presents Intended) _).1 h2 (fun _ => 0) (fun _ => ∅)
  rw [sat_interp, SFm.sat_neg] at h3
  exact h3 (models_zfc (fun ψ hψ => intended_models ψ (.core hψ)) φ hφ _)
/-- the ZFC list is not trivial: the empty relation on one point is not a model -/
example : ¬ ∀ φ, ZFC φ → ∀ s, φ.sat (fun _ _ : Unit => False) s := fun h => by
  have := h _ .pairing (fun _ => ())
  simp [ZF.pairing] at this
/-- **Totality cannot be dropped.** Shifting all values up by one keeps every other
core axiom, but Extensionality of the coded sets fails. -/
theorem without_totality : ∃ S : Str Position.Ord (Set Position.Ord),
    (∀ φ, Core φ → φ ≠ Ax.totality → ∀ s t, S.sat s t φ) ∧
    ¬ ∀ s, ZF.extensionality.sat S.E s := by
  let v : Set Position.Ord → Position.Ord := fun X => 2 + value X
  have v_lt : ∀ {X Y}, value X < value Y → v X < v Y := fun h => (add_lt_add_iff_left 2).2 h
  refine ⟨ordStr v, ?_, fun h => ?_⟩
  · intro φ hφ ne s t
    cases hφ with
    | base h => exact BaseModel.arith (S := ordStr v) _ h s t
    | totality => exact absurd rfl ne
    | uniqueness =>
      have := CoreModel.core (S := Intended) _ .uniqueness s t
      simp only [Ax.uniqueness, sat_allC, sat_allO, sat_imp, sat_isNum, sat_eq, sat_ceq, tm_var,
        tm_val, scons_zero, scons_one] at this ⊢
      exact fun X Y l m hX hY h => this X Y l m hX hY (add_left_cancel h)
    | valuation3 =>
      have := CoreModel.core (S := Intended) _ .valuation3 s t
      simp only [Ax.valuation3, sat_allC, sat_allO, sat_imp, sat_isNum, sat_lt, tm_var,
        tm_val, scons_zero, scons_one] at this ⊢
      exact fun X Y l m hX hY h => v_lt (this X Y l m hX hY h)
  · have h1 := h (fun _ => 0)
    simp only [ZF.extensionality, SFm.sat_all, SFm.sat_imp, SFm.sat_iff, SFm.sat_mem, SFm.sat_eq,
      scons_zero, scons_one, scons_two] at h1
    have no : ∀ x < (2 : Position.Ord), ∀ z, ¬ (ordStr v).E z x := by
      rintro x hx z ⟨X, l, _, e, _⟩
      have : (2 : Position.Ord) ≤ x := e ▸ (le_self_add : (2:Position.Ord) ≤ 2 + value X)
      exact absurd hx (not_lt.2 this)
    have := h1 0 1 fun z => ⟨fun h => absurd h (no 0 (by norm_num) z), fun h => absurd h (no 1 (by norm_num) z)⟩
    exact zero_ne_one this

/-! Shortcuts that must fail -/
example : True := by
  fail_if_success exact (ia_consistent : ¬ Consistent (Th IA))
  fail_if_success exact (trivial : Proves (Th IA) Fm.bot.sentence)
  fail_if_success exact (by decide : Consistent (Th IA))
  fail_if_success exact (by simp : ∀ φ, ZFC φ → Proves (Th Core) φ.interp.sentence)
  trivial
end InfArith.Adversarial
#print axioms InfArith.Adversarial.ia_not_neg
#print axioms InfArith.Adversarial.without_totality
