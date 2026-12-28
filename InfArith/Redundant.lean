import InfArith.Main

/-! # Valuation 2 and Successor Cardinals follow from the core axioms -/
namespace InfArith
universe u
section
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : BaseModel S]
include M
theorem inj_iff {F : K} {x y : O} : S.Inj F x y ↔
    (∀ a, a < x → ∃ b, b < y ∧ S.mem (pr S a b) F) ∧
    ∀ a b c d, a < x → c < x → S.mem (pr S a b) F → S.mem (pr S c d) F → (a = c ↔ b = d) := by
  simp only [Str.Inj, OrdModel.lt_iff, isPair_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => by obtain ⟨b, _, hb, rfl, h⟩ := h1 a ha; exact ⟨b, hb, h⟩,
      fun a b c d ha hc h h' => h2 a b c d _ _ ha hc rfl rfl h h'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => by obtain ⟨b, hb, h⟩ := h1 a ha; exact ⟨b, _, hb, rfl, h⟩,
      fun a b c d p q ha hc hp hq h h' => h2 a b c d ha hc (hp ▸ h) (hq ▸ h')⟩

variable (S) in
/-- the order that `F` induces on its range -/
def Rng (F : K) (y z : O) : Prop :=
  ∃ a b u v, a ≤ b ∧ b < y ∧ S.mem (pr S a u) F ∧ S.mem (pr S b v) F ∧ z = pr S u v

/-- the induced order determines the domain -/
theorem rng_le {F F' : K} {x y y' : O} (h : S.Inj F y x) (h' : S.Inj F' y' x)
    (e : ∀ z, Rng S F y z ↔ Rng S F' y' z) : y ≤ y' := by
  obtain ⟨f1, f2⟩ := inj_iff.1 h
  obtain ⟨g1, g2⟩ := inj_iff.1 h'
  have key : ∀ a, a < y → ∃ a', a' < y' ∧ a ≤ a' ∧
      ∃ u, S.mem (pr S a u) F ∧ S.mem (pr S a' u) F' := by
    refine ind S (P := fun a => a < y → ∃ a', a' < y' ∧ a ≤ a' ∧
      ∃ u, S.mem (pr S a u) F ∧ S.mem (pr S a' u) F') (by dfn) (fun a ih ha => ?_)
    obtain ⟨u, _, hu⟩ := f1 a ha
    obtain ⟨a', b', p, q, hab, hb, h1, h2, h3⟩ := (e _).1 ⟨a, a, u, u, le_rfl, ha, hu, hu, rfl⟩
    obtain ⟨rfl, rfl⟩ := pr_inj h3
    refine ⟨a', lt_of_le_of_lt hab hb, not_lt.1 fun hlt => ?_, u, hu, h1⟩
    obtain ⟨a'', ha'', hle, w, hw, hw'⟩ := ih a' hlt (hlt.trans ha)
    obtain ⟨c, d, p, q, hcd, hd, k1, k2, k3⟩ := (e _).1 ⟨a', a, w, u, hlt.le, ha, hw, hu, rfl⟩
    obtain ⟨rfl, rfl⟩ := pr_inj k3
    have ha' := lt_of_le_of_lt hab hb
    have e1 : c = a'' := (g2 _ _ _ _ (lt_of_le_of_lt hcd hd) ha'' k1 hw').2 rfl
    have e2 : d = a' := (g2 _ _ _ _ hd ha' k2 h1).2 rfl
    subst e1 e2
    have e3 : c = d := le_antisymm hcd hle
    subst e3
    have : w = u := (g2 _ _ _ _ ha' ha' k1 k2).1 rfl
    subst this
    exact absurd ((f2 _ _ _ _ (hlt.trans ha) ha hw hu).2 rfl) hlt.ne
  refine not_lt.1 fun hlt => ?_
  obtain ⟨a', h1, h2, _⟩ := key y' hlt
  exact absurd (lt_of_le_of_lt h2 h1) (lt_irrefl _)

end
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : CoreModel S]
include M

theorem valuation2_holds (s : ℕ → O) (t : ℕ → K) : S.sat s t Ax.valuation2 := by
  simp only [Ax.valuation2, sat_allC, sat_allO, sat_imp, sat_isNum, sat_bit1, sat_lt, tm_var,
    tm_val, scons_zero, scons_one, M.lt_iff]
  exact fun X l y hX hy => E_lt ((E_val hX y).2 hy)

/-- **Successor Cardinals**, derived. -/
theorem ex_card (x : O) : ∃ k, x < k ∧ S.IsCard k := by
  have dInj : ∀ {X} {f g : (ℕ → O) → (ℕ → K) → O}, DfK S X → DfO S f → DfO S g →
      Dfn S (fun s t => S.Inj (X s t) (f s t) (g s t)) := fun hX hf hg =>
    Dfn.appC2 (R := S.Inj) ((Dfn.ofFm (F.inj 0 (.var 0) (.var 1))).congr fun s t => by simp) hX hf hg
  have dA : Dfn S (fun s _ => ∃ F, S.Inj F (s 0) x) :=
    Dfn.exC (dInj (DfK.var 0) (DfO.var 0) (DfO.const x))
  -- bound for the codes
  obtain ⟨l, hl⟩ := ex_suits (S := S) x x
  have hl' := suits_iff.1 hl
  obtain ⟨o, ho⟩ := set_ex (S := S) (P := fun z => z < S.mul (S.mul l l) l) (by dfn) ⟨_, fun _ h => h⟩
  obtain ⟨m, hm⟩ := sub_bdd (S := S) o
  let Φ : O → O → Prop := fun y r => ∃ F, S.Inj F y x ∧ ∀ z, S.E z r ↔ Rng S F y z
  have dRng : Dfn S (fun s t => Rng S (t 0) (s 1) (s 2)) := by unfold Rng; dfn
  have dΦ : Dfn S (fun s _ => Φ (s 0) (s 1)) := by
    refine Dfn.exC (Dfn.and (dInj (DfK.var 0) (DfO.var 0) (DfO.const x)) (Dfn.all ?_))
    refine Dfn.iff (by dfn) ?_
    exact dRng.ren (fun n => match n with | 0 => 0 | 1 => 1 | n+2 => 0) id
  have ex : ∀ y, (∃ F, S.Inj F y x) → ∃ r, r < m ∧ Φ y r := by
    rintro y ⟨F, hF⟩
    obtain ⟨f1, f2⟩ := inj_iff.1 hF
    have val : ∀ a u, a < y → S.mem (pr S a u) F → u < x := by
      intro a u ha h
      obtain ⟨b, hb, h'⟩ := f1 a ha
      exact (f2 _ _ _ _ ha ha h h').1 rfl ▸ hb
    have bd : ∀ z, Rng S F y z → z < S.mul (S.mul l l) l := by
      rintro z ⟨a, b, u, v, hab, hb, h1, h2, rfl⟩
      exact pr_ub (suits_iff.2 ⟨hl'.1, (val a u (lt_of_le_of_lt hab hb) h1).trans hl'.2.1,
        (val b v hb h2).trans hl'.2.1, hl'.2.2.2⟩)
    obtain ⟨r, hr⟩ := set_ex (S := S) (P := fun z => Rng S F y z) (by unfold Rng; dfn) ⟨_, bd⟩
    exact ⟨r, hm r fun z hz => (ho z).2 (bd z ((hr z).1 hz)), F, hF, hr⟩
  obtain ⟨k0, hk0⟩ := repl S (φ := fun y r => Φ y r ∧ ∀ r', Φ y r' → r ≤ r')
    (ψ := fun y => ∃ F, S.Inj F y x) (by dfn) dA m (fun y hy => by
      obtain ⟨r, hr, h⟩ := ex y hy
      obtain ⟨r0, h0, h1⟩ := least S (P := fun r => Φ y r) (by dfn) ⟨r, h⟩
      exact ⟨r0, lt_of_le_of_lt (h1 r h) hr, h0, h1⟩) (by
      rintro y r y' r' ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨fun e => ?_, fun e => ?_⟩
      · subst e; exact le_antisymm (h2 _ h3) (h4 _ h1)
      · subst e
        obtain ⟨F, hF, e1⟩ := h1
        obtain ⟨F', hF', e2⟩ := h3
        have e3 : ∀ z, Rng S F y z ↔ Rng S F' y' z := fun z => (e1 z).symm.trans (e2 z)
        exact le_antisymm (rng_le hF hF' e3) (rng_le hF' hF fun z => (e3 z).symm))
  obtain ⟨k, hk, hkl⟩ := least S (P := fun y => ¬ ∃ F, S.Inj F y x) dA.not
    ⟨k0, fun h => absurd (hk0 _ h) (lt_irrefl _)⟩
  refine ⟨k, not_le.1 fun hle => hk ?_, fun y hy => ?_⟩
  · obtain ⟨F, hF⟩ := comp S (P := fun p => ∃ a, a < k ∧ p = pr S a a) (by dfn)
    refine ⟨F, inj_iff.2 ⟨fun a ha => ⟨a, lt_of_lt_of_le ha hle, (hF _).2 ⟨a, ha, rfl⟩⟩, ?_⟩⟩
    intro a b c d _ _ h h'
    obtain ⟨u, _, e⟩ := (hF _).1 h
    obtain ⟨v, _, e'⟩ := (hF _).1 h'
    obtain ⟨rfl, rfl⟩ := pr_inj e
    obtain ⟨rfl, rfl⟩ := pr_inj e'
    exact Iff.rfl
  · rintro ⟨G, hG⟩
    rw [M.lt_iff] at hy
    have : ∃ F, S.Inj F y x := by_contra fun h => absurd (hkl y h) (not_le.2 hy)
    obtain ⟨F, hF⟩ := this
    obtain ⟨f1, f2⟩ := inj_iff.1 hF
    obtain ⟨g1, g2⟩ := inj_iff.1 hG
    obtain ⟨H, hH⟩ := comp S (P := fun p => ∃ a b c, a < k ∧ b < y ∧ S.mem (pr S a b) G ∧
      S.mem (pr S b c) F ∧ p = pr S a c) (by dfn)
    refine hk ⟨H, inj_iff.2 ⟨fun a ha => ?_, fun a b c d _ _ h h' => ?_⟩⟩
    · obtain ⟨b, hb, h1⟩ := g1 a ha
      obtain ⟨c, hc, h2⟩ := f1 b hb
      exact ⟨c, hc, (hH _).2 ⟨a, b, c, ha, hb, h1, h2, rfl⟩⟩
    · obtain ⟨a, i, b, ha, hi, h1, h2, e⟩ := (hH _).1 h
      obtain ⟨c, j, d, hc, hj, h3, h4, e'⟩ := (hH _).1 h'
      obtain ⟨rfl, rfl⟩ := pr_inj e
      obtain ⟨rfl, rfl⟩ := pr_inj e'
      exact (g2 _ _ _ _ ha hc h1 h3).trans (f2 _ _ _ _ hi hj h2 h4)
theorem successorCardinals_holds (s : ℕ → O) (t : ℕ → K) : S.sat s t Ax.successorCardinals := by
  simp only [Ax.successorCardinals, sat_allO, sat_exO, sat_and, sat_lt, sat_isCard, tm_var,
    scons_zero, scons_one, M.lt_iff]
  exact ex_card
end InfArith
