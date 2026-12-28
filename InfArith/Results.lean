import InfArith.Bridge
import InfArith.Ackermann
import InfArith.Posted

/-! # Results in final form -/
namespace InfArith
universe u
open Ground

theorem Core.sub {φ} (h : Core φ) : IA φ := .core h
/-- Any model of the order axioms can be presented with a `LinearOrder`. -/
theorem ex_ordModel {O K : Type u} [hO : Nonempty O] [hK : Nonempty K] {S : Str O K}
    (h : S.Models OrdAx) : ∃ _ : LinearOrder O, OrdModel S := by
  classical
  obtain ⟨X⟩ := id hK
  obtain ⟨a⟩ := id hO
  have h1 := h _ .irrefl (fun _ => a) (fun _ => X)
  have h2 := h _ .trans (fun _ => a) (fun _ => X)
  have h3 := h _ .connected (fun _ => a) (fun _ => X)
  simp only [Ax.irrefl, sat_allO, sat_neg, sat_lt, tm_var, scons_zero] at h1
  simp only [Ax.trans, sat_allO, sat_imp, sat_lt, tm_var, scons_zero, scons_one, scons_two] at h2
  simp only [Ax.connected, sat_allO, sat_imp, sat_neg, sat_eq, sat_or, sat_lt, tm_var, scons_zero,
    scons_one] at h3
  let L : LinearOrder O :=
    { le := fun a b => a = b ∨ S.lt a b
      lt := S.lt
      le_refl := fun a => .inl rfl
      le_trans := by
        rintro a b c (rfl | h) (rfl | h')
        · exact .inl rfl
        · exact .inr h'
        · exact .inr h
        · exact .inr (h2 _ _ _ h h')
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · intro h
          refine ⟨.inr h, ?_⟩
          rintro (rfl | h')
          · exact h1 _ h
          · exact h1 _ (h2 _ _ _ h h')
        · rintro ⟨rfl | h, h'⟩
          · exact absurd (.inl rfl) h'
          · exact h
      le_antisymm := by
        rintro a b (rfl | h) (h' | h')
        · rfl
        · rfl
        · exact h'.symm
        · exact absurd (h2 _ _ _ h h') (h1 _)
      le_total := by
        intro a b
        by_cases e : a = b
        · exact .inl (.inl e)
        · exact (h3 a b e).imp .inr .inr
      toDecidableLE := Classical.decRel _ }
  exact ⟨L, ⟨fun _ _ => Iff.rfl, h, hO, hK⟩⟩
theorem ex_coreModel {O K : Type u} [Nonempty O] [Nonempty K] {S : Str O K}
    (h : S.Models Core) : ∃ _ : LinearOrder O, CoreModel S := by
  obtain ⟨L, M⟩ := ex_ordModel (S := S) fun φ hφ => h φ (.base (.ord hφ))
  exact ⟨L, { toOrdModel := M, arith := fun φ hφ => h φ (.base hφ), core := h }⟩
/-- the ordinals of any model of the core axioms satisfy ZFC under digit membership -/
theorem models_zfc {O K : Type u} [Nonempty O] [Nonempty K] {S : Str O K} (h : S.Models Core)
    (φ : SFm) (hφ : ZFC φ) (s : ℕ → O) : φ.sat S.E s := by
  obtain ⟨_, _⟩ := ex_coreModel h
  exact models_zfc_aux φ hφ s

/-- **Main Theorem.** Already the core axioms prove each axiom of ZFC, read with
quantifiers over all ordinals and digit membership. -/
theorem core_proves_zfc (φ : SFm) (h : ZFC φ) : Proves (Th Core) φ.interp.sentence :=
  th_proves fun O K _ _ S hS s t => (sat_interp S φ s t).2 (models_zfc hS φ h s)
/-- **Main Theorem**, for the full list of axioms. -/
theorem ia_proves_zfc (φ : SFm) (h : ZFC φ) : Proves (Th IA) φ.interp.sentence :=
  th_proves fun O K _ _ S hS s t =>
    (sat_interp S φ s t).2 (models_zfc (fun ψ hψ => hS ψ (.core hψ)) φ h s)
theorem zfct_models {O K : Type u} [Nonempty O] [Nonempty K] {S : Str O K} (h : S.Models Core) :
    Rel2 S.E ⊨ ZFCT := by
  have : Nonempty (Rel2 S.E) := ‹Nonempty O›
  refine ⟨fun σ ⟨φ, hφ, e⟩ => e ▸ ?_⟩
  exact (re_ssentence φ).2 fun s => models_zfc h φ hφ s
/-- **Interpretation.** Every theorem of ZFC becomes a theorem of the core axioms. -/
theorem core_interprets_zfc (φ : SFm) (h : Proves ZFCT φ.sentence) :
    Proves (Th Core) φ.interp.sentence :=
  th_proves fun O K hO _ S hS s t => (sat_interp S φ s t).2 <| by
    have : Nonempty (Rel2 S.E) := hO
    exact (re_ssentence (M := Rel2 S.E) φ).1 (proves_sound h (Rel2 S.E) (zfct_models hS)) s
/-- **Relative consistency.** -/
theorem zfc_consistent_of_core (h : Consistent (Th Core)) : Consistent ZFCT := by
  obtain ⟨O, K, hO, _, S, hS⟩ := th_model h
  have : Nonempty (Rel2 S.E) := hO
  have := zfct_models hS
  exact Ground.soundness (FirstOrder.Language.Theory.Model.isSatisfiable (Rel2 S.E))
/-- **Consistency**, in Lean's type theory. -/
theorem ia_consistent : Consistent (Th IA) := by
  have : Nonempty Position.Ord := ⟨0⟩
  have : Nonempty (Set Position.Ord) := ⟨∅⟩
  exact th_consistent Intended intended_models
theorem core_proves_valuation2 : Proves (Th Core) Ax.valuation2.sentence :=
  th_proves fun O K _ _ S hS s t => by
    obtain ⟨_, _⟩ := ex_coreModel hS
    exact valuation2_holds s t
theorem core_proves_successorCardinals : Proves (Th Core) Ax.successorCardinals.sentence :=
  th_proves fun O K _ _ S hS s t => by
    obtain ⟨_, _⟩ := ex_coreModel hS
    exact successorCardinals_holds s t
/-- **Pairing** is total, single-valued and one-to-one in every model of the
order, class and arithmetic axioms. -/
theorem pairing_total_injective {O K : Type u} [Nonempty O] [Nonempty K] (S : Str O K)
    (h : S.Models Base) : (∀ a b, ∃! p, S.IsPair p a b) ∧
    ∀ p a b a' b', S.IsPair p a b → S.IsPair p a' b' → a = a' ∧ b = b' := by
  obtain ⟨_, M⟩ := ex_ordModel (S := S) fun φ hφ => h φ (.ord hφ)
  have : BaseModel S := { toOrdModel := M, arith := h }
  refine ⟨fun a b => ⟨pr S a b, isPair_iff.2 rfl, fun _ => isPair_iff.1⟩, fun p a b a' b' h h' => ?_⟩
  exact pr_inj ((isPair_iff.1 h).symm.trans (isPair_iff.1 h'))
/-- **Agreement with Ackermann.** In every model of IA, for the finite ordinals
`f 0, f 1, …`, `f j ∈ f n` holds exactly if binary digit `j` of `n` is `1`. -/
theorem ackermann_agreement {O K : Type u} [Nonempty O] [Nonempty K] (S : Str O K)
    (h : S.Models IA) (f : ℕ → O) (h0 : S.IsZero (f 0)) (h1 : ∀ n, S.IsSucc (f n) (f (n+1)))
    (j n : ℕ) : S.E (f j) (f n) ↔ n.testBit j = true := by
  obtain ⟨_, _⟩ := ex_coreModel (S := S) fun ψ hψ => h ψ (.core hψ)
  have e : ∀ n, f n = fin S n := by
    intro n
    induction n with
    | zero => exact isZero_zer.1 h0
    | succ n ih => exact (isSucc_sc.1 (h1 n)).trans (by rw [ih]; rfl)
  rw [e, e]
  exact ackermann (h _ .valuation4) j n
/-- **The posted commutative arithmetic is inconsistent.** -/
theorem posted_inconsistent : ¬ Consistent (Th PostedAx) := by
  intro h
  obtain ⟨O, K, _, _, S, hS⟩ := th_model h
  obtain ⟨_, _⟩ := ex_ordModel (S := S) fun φ hφ => hS φ (.ord hφ)
  exact posted_false hS
/-- **Pairing with the plain least limit** gives `⟨0,1⟩ = ⟨ω,0⟩`. -/
theorem plain_pair_collision (v : Set Ordinal.{0} → Ordinal.{0}) :
    (ordStr v).PlainPair (Ordinal.omega0 * Ordinal.omega0) 0 1 ∧
    (ordStr v).PlainPair (Ordinal.omega0 * Ordinal.omega0) Ordinal.omega0 0 := plain_collision v
end InfArith
