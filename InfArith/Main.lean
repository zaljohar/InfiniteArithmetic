import InfArith.Sets
import InfArith.ZFC

/-! # The ordinals under digit membership satisfy ZFC -/
namespace InfArith
universe u
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : CoreModel S]
include M

theorem dfn_zf (φ : SFm) (s : ℕ → O) :
    ∀ f : ℕ → ℕ, Dfn S (fun s' _ => φ.sat S.E ((fun n => if f n = 0 then s n else s' (f n - 1)))) := by
  intro f
  have := M.neK
  refine ⟨φ.interp, fun n => if f n = 0 then .inr (s n) else .inl (f n - 1), fun n => .inl n,
    fun s' t => ?_⟩
  rw [sat_interp]
  have : res (fun n => if f n = 0 then Sum.inr (s n) else Sum.inl (f n - 1)) s'
      = (fun n => if f n = 0 then s n else s' (f n - 1)) := by
    funext n; simp only [res]; split <;> rfl
  rw [this]
theorem dfn_zf1 (φ : SFm) (s : ℕ → O) : Dfn S (fun s' _ => φ.sat S.E (scons (s' 0) s)) := by
  have h := dfn_zf (S := S) φ (scons (s 0) s) (fun n => if n = 0 then 1 else 0)
  refine h.congr fun s' t => ?_
  have : (fun n => if (if n = 0 then 1 else 0) = 0 then scons (s 0) s n
      else s' ((if n = 0 then 1 else 0) - 1)) = scons (s' 0) s := by
    funext n; cases n <;> simp
  rw [this]
theorem dfn_zf2 (φ : SFm) (s : ℕ → O) :
    Dfn S (fun s' _ => φ.sat S.E (scons (s' 0) (scons (s' 1) s))) := by
  have h := dfn_zf (S := S) φ (scons (s 0) (scons (s 0) s))
    (fun n => if n = 0 then 1 else if n = 1 then 2 else 0)
  refine h.congr fun s' t => ?_
  have : (fun n => if (if n = 0 then 1 else if n = 1 then 2 else 0) = 0
      then scons (s 0) (scons (s 0) s) n
      else s' ((if n = 0 then 1 else if n = 1 then 2 else 0) - 1))
      = scons (s' 0) (scons (s' 1) s) := by
    funext n; rcases n with _ | _ | n <;> simp
  rw [this]

theorem m_ext (s : ℕ → O) : ZF.extensionality.sat S.E s := by
  simp only [ZF.extensionality, SFm.sat_all, SFm.sat_imp, SFm.sat_iff, SFm.sat_mem, SFm.sat_eq]
  exact fun x y h => E_ext h
theorem m_found (s : ℕ → O) : ZF.foundation.sat S.E s := by
  simp only [ZF.foundation, SFm.sat_all, SFm.sat_imp, SFm.sat_ex, SFm.sat_and, SFm.sat_neg,
    SFm.sat_mem, scons_zero, scons_one, scons_two]
  intro x hx
  obtain ⟨m, hm, h⟩ := least S (P := fun y => S.E y x) (by dfn) hx
  exact ⟨m, hm, fun z hz hzx => absurd (E_lt hz) (not_lt.2 (h z hzx))⟩
theorem m_pair (s : ℕ → O) : ZF.pairing.sat S.E s := by
  simp only [ZF.pairing, SFm.sat_all, SFm.sat_ex, SFm.sat_iff, SFm.sat_or, SFm.sat_mem,
    SFm.sat_eq, scons_zero, scons_one, scons_two, scons_three]
  intro a b
  refine set_ex (S := S) (P := fun z => z = a ∨ z = b) (by dfn) ⟨sc S (max a b), ?_⟩
  rintro y (rfl | rfl)
  · exact lt_sc_iff.2 (le_max_left _ _)
  · exact lt_sc_iff.2 (le_max_right _ _)
theorem m_union (s : ℕ → O) : ZF.union.sat S.E s := by
  simp only [ZF.union, SFm.sat_all, SFm.sat_ex, SFm.sat_iff, SFm.sat_and, SFm.sat_mem,
    scons_zero, scons_one, scons_two, scons_three]
  intro x
  exact set_ex (S := S) (P := fun y => ∃ z, S.E z x ∧ S.E y z) (by dfn)
    ⟨x, fun y ⟨z, hz, hy⟩ => (E_lt hy).trans (E_lt hz)⟩
theorem m_power (s : ℕ → O) : ZF.powerSet.sat S.E s := by
  simp only [ZF.powerSet, SFm.sat_all, SFm.sat_ex, SFm.sat_iff, SFm.sat_imp, SFm.sat_mem,
    scons_zero, scons_one, scons_two, scons_three]
  intro x
  exact set_ex (S := S) (P := fun y => ∀ z, S.E z y → S.E z x) (by dfn) (sub_bdd x)
theorem m_inf (s : ℕ → O) : ZF.infinity.sat S.E s := by
  simp only [ZF.infinity, SFm.sat_all, SFm.sat_ex, SFm.sat_iff, SFm.sat_imp, SFm.sat_and,
    SFm.sat_or, SFm.sat_neg, SFm.sat_mem, SFm.sat_eq, scons_zero, scons_one, scons_two]
  have ex : ∀ y : O, ∃ x, ∀ z, S.E z x ↔ (S.E z y ∨ z = y) := fun y =>
    set_ex (S := S) (P := fun z => S.E z y ∨ z = y) (by dfn)
      ⟨sc S y, fun z h => lt_sc_iff.2 (h.elim (fun h => (E_lt h).le) (fun h => h.le))⟩
  choose G hG using ex
  have dG : DfO S (fun s _ => G (s 0)) := by
    refine Dfn.congr (P := fun s _ => ∀ z, S.E z (s 0) ↔ (S.E z (s 1) ∨ z = s 1)) (by dfn) fun s t => ?_
    exact ⟨fun h z => by rw [h]; exact hG _ z, fun h => E_ext (S := S) fun z => (h z).trans (hG _ z).symm⟩
  obtain ⟨e, he⟩ := set_ex (S := S) (P := fun _ => False) (Dfn.const _) ⟨zer S, fun _ h => h.elim⟩
  obtain ⟨N, hb, hc, hN⟩ := iteration (S := S) (c := e) dG fun x => E_lt ((hG x x).2 (.inr rfl))
  obtain ⟨w, hw⟩ := set_ex (S := S) (P := fun z => S.mem z N) (by dfn) hb
  exact ⟨w, ⟨e, (hw e).2 hc, fun z hz => (he z).1 hz⟩,
    fun y hy => ⟨G y, (hw _).2 (hN y ((hw y).1 hy)), hG y⟩⟩
theorem m_sep (φ : SFm) (s : ℕ → O) : (ZF.separation φ).sat S.E s := by
  simp only [ZF.separation, SFm.sat_all, SFm.sat_ex, SFm.sat_iff, SFm.sat_and, SFm.sat_mem,
    SFm.sat_ren, scons_zero, scons_one, scons_two]
  intro x
  have h : ∀ y z, scons z (scons y (scons x s)) ∘
      ZF.sepRen = scons z (scons x s) := by
    intro y z; funext n; cases n <;> rfl
  simp only [h]
  have := dfn_zf1 (S := S) φ (scons x s)
  exact set_ex (S := S) (P := fun z => S.E z x ∧ φ.sat S.E (scons z (scons x s))) (by dfn)
    ⟨x, fun y hy => E_lt hy.1⟩
theorem m_repl (φ : SFm) (s : ℕ → O) : (ZF.replacement φ).sat S.E s := by
  simp only [ZF.replacement, SFm.sat_all, SFm.sat_ex, SFm.sat_iff, SFm.sat_imp, SFm.sat_and,
    SFm.sat_mem, SFm.sat_eq, SFm.sat_ren, scons_zero, scons_one, scons_three, scons_two]
  intro x
  have h1 : ∀ a b c, scons c (scons b (scons a (scons x s))) ∘
      ZF.replRen1 = scons a (scons b (scons x s)) := by
    intro a b c; funext n; rcases n with _ | _ | n <;> rfl
  have h2 : ∀ a b c, scons c (scons b (scons a (scons x s))) ∘
      ZF.replRen2 = scons a (scons c (scons x s)) := by
    intro a b c; funext n; rcases n with _ | _ | n <;> rfl
  have h3 : ∀ a b c, scons c (scons b (scons a (scons x s))) ∘
      ZF.replRen3 = scons c (scons b (scons x s)) := by
    intro a b c; funext n; rcases n with _ | _ | n <;> rfl
  simp only [h1, h2, h3]
  intro fn
  let R : O → O → Prop := fun u w => φ.sat S.E (scons u (scons w (scons x s)))
  have dR : Dfn S (fun s _ => R (s 0) (s 1)) := dfn_zf2 (S := S) φ (scons x s)
  have dR' : Dfn S (fun s _ => R (s 1) (s 0)) := Dfn.app2 dR (DfO.var 1) (DfO.var 0)
  change ∀ u, S.E u x → ∀ w w', R u w → R u w' → w = w' at fn
  change ∃ y, ∀ w, S.E w y ↔ ∃ u, S.E u x ∧ R u w
  refine set_ex (S := S) (P := fun w => ∃ u, S.E u x ∧ R u w) (by dfn) ?_
  refine repl S (φ := fun w u => S.E u x ∧ R u w ∧ ∀ u', S.E u' x ∧ R u' w → u ≤ u')
    (ψ := fun w => ∃ u, S.E u x ∧ R u w) (by dfn) (by dfn) x ?_ ?_
  · intro w hw
    obtain ⟨u, hu, hl⟩ := least S (P := fun u => S.E u x ∧ R u w) (by dfn) hw
    exact ⟨u, E_lt hu.1, hu.1, hu.2, hl⟩
  · rintro w u w' u' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; exact le_antisymm (a3 _ ⟨b1, b2⟩) (b3 _ ⟨a1, a2⟩)
    · subst e; exact fn u a1 _ _ a2 b2
theorem m_choice (s : ℕ → O) : ZF.choice.sat S.E s := by
  simp only [ZF.choice, SFm.sat_all, SFm.sat_ex, SFm.sat_imp, SFm.sat_and,
    SFm.sat_mem, SFm.sat_eq, scons_zero, scons_one, scons_three, scons_two]
  rintro x ⟨ne, dj⟩
  obtain ⟨c, hc⟩ := set_ex (S := S) (P := fun m => ∃ z, S.E z x ∧ S.E m z ∧ ∀ w, S.E w z → m ≤ w)
    (by dfn) ⟨x, fun m ⟨z, hz, hm, _⟩ => (E_lt hm).trans (E_lt hz)⟩
  refine ⟨c, fun z hz => ?_⟩
  obtain ⟨m, hm, hl⟩ := least S (P := fun y => S.E y z) (by dfn) (ne z hz)
  refine ⟨m, ⟨hm, (hc m).2 ⟨z, hz, hm, hl⟩⟩, fun w ⟨hw, hwc⟩ => ?_⟩
  obtain ⟨z', hz', hw', hl'⟩ := (hc w).1 hwc
  obtain rfl := dj z z' hz hz' ⟨w, hw, hw'⟩
  exact le_antisymm (hl' m hm) (hl w hw)

/-- **Main Theorem, semantic form**, for models presented with a linear order. -/
theorem models_zfc_aux (φ : SFm) (h : ZFC φ) (s : ℕ → O) : φ.sat S.E s := by
  cases h with
  | extensionality => exact m_ext s
  | foundation => exact m_found s
  | pairing => exact m_pair s
  | union => exact m_union s
  | powerSet => exact m_power s
  | infinity => exact m_inf s
  | separation φ => exact m_sep φ s
  | replacement φ => exact m_repl φ s
  | choice => exact m_choice s
end InfArith
