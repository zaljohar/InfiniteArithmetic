import InfArith.Definable

/-!
# Models of the order and class axioms: order, successor, limits
-/
namespace InfArith
universe u

/-- A model of the order and class axioms, with its order presented as a `LinearOrder`. -/
class OrdModel {O K : Type u} [LinearOrder O] (S : Str O K) : Prop where
  lt_iff : ∀ a b, S.lt a b ↔ a < b
  ax : S.Models OrdAx
  neO : Nonempty O
  neK : Nonempty K

/-- A model with ordinal arithmetic. -/
class BaseModel {O K : Type u} [LinearOrder O] (S : Str O K) : Prop extends OrdModel S where
  arith : S.Models Base
/-- A model of all the core axioms. -/
class CoreModel {O K : Type u} [LinearOrder O] (S : Str O K) : Prop extends BaseModel S where
  core : S.Models Core

variable {O K : Type u} [LinearOrder O] {S : Str O K}

section
variable {f g k : (ℕ → O) → (ℕ → K) → O}
theorem Dfn.olt [OrdModel S] (hf : DfO S f) (hg : DfO S g) :
    Dfn S (fun s t => f s t < g s t) :=
  (Dfn.lt hf hg).congr fun _ _ => (OrdModel.lt_iff _ _).symm
theorem Dfn.ole [OrdModel S] (hf : DfO S f) (hg : DfO S g) :
    Dfn S (fun s t => f s t ≤ g s t) :=
  (Dfn.olt hg hf).not.congr fun _ _ => not_lt.symm
end
theorem DfnRule.LT.lt [OrdModel S] {f g : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) (hg : DfO S g) :
    Dfn S (fun s t => f s t < g s t) := Dfn.olt hf hg
theorem DfnRule.LE.le [OrdModel S] {f g : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) (hg : DfO S g) :
    Dfn S (fun s t => f s t ≤ g s t) := Dfn.ole hf hg

theorem env1 [Nonempty O] [Nonempty K] {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) :
    ∃ (φ : Fm) (e : ℕ → O) (t : ℕ → K), ∀ x, P x ↔ S.sat (scons x e) t φ := by
  obtain ⟨φ, a, b, hφ⟩ := hP
  obtain ⟨f, a', hf⟩ := res_split a
  let e0 : ℕ → O := fun _ => Classical.arbitrary O
  let t0 : ℕ → K := fun _ => Classical.arbitrary K
  refine ⟨φ.ren f id, res a' e0, res b t0, fun x => ?_⟩
  rw [sat_ren, ← hf]
  exact hφ (scons x e0) t0

theorem env2 [Nonempty O] [Nonempty K] {P : O → O → Prop}
    (hP : Dfn S (fun s _ => P (s 0) (s 1))) :
    ∃ (φ : Fm) (e : ℕ → O) (t : ℕ → K), ∀ x y, P x y ↔ S.sat (scons x (scons y e)) t φ := by
  obtain ⟨φ, a, b, hφ⟩ := hP
  obtain ⟨f, a', hf⟩ := res_split2 a
  let e0 : ℕ → O := fun _ => Classical.arbitrary O
  let t0 : ℕ → K := fun _ => Classical.arbitrary K
  refine ⟨φ.ren f id, res a' e0, res b t0, fun x y => ?_⟩
  rw [sat_ren, ← hf]
  exact hφ (scons x (scons y e0)) t0

section
variable (S) [M : OrdModel S]
include M

theorem least {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) (hx : ∃ x, P x) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  have := M.neO; have := M.neK
  obtain ⟨φ, e, t, h⟩ := env1 hP
  have := M.ax _ (.wellFounded φ) e t
  simp only [Ax.wellFounded, sat_imp, sat_exO, sat_and, sat_allO, sat_neg, sat_lt, tm_var,
    sat_ren, scons_up, M.lt_iff, not_lt] at this
  simp only [h] at hx ⊢
  exact this hx

theorem ind {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0)))
    (step : ∀ x, (∀ y, y < x → P y) → P x) (x : O) : P x := by
  by_contra hx
  obtain ⟨a, ha, hl⟩ := least S (P := fun x => ¬ P x) hP.not ⟨x, hx⟩
  exact ha (step a fun y hy => by_contra fun h => absurd (hl y h) (not_le.2 hy))

theorem comp {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) :
    ∃ X, ∀ y, S.mem y X ↔ P y := by
  have := M.neO; have := M.neK
  obtain ⟨φ, e, t, h⟩ := env1 hP
  have := M.ax _ (.comprehension φ) e t
  simp only [Ax.comprehension, sat_exC, sat_allO, sat_iff, sat_mem, tm_var, sat_ren] at this
  obtain ⟨X, hX⟩ := this
  exact ⟨X, fun y => (hX y).trans (h y).symm⟩

theorem cext {X Y : K} (h : ∀ y, S.mem y X ↔ S.mem y Y) : X = Y := by
  have := M.neO; have := M.neK
  have := M.ax _ .extensionality (fun _ => Classical.arbitrary O) (fun _ => X)
  simp only [Ax.extensionality, sat_allC, sat_imp, sat_allO, sat_iff, sat_mem, sat_ceq] at this
  exact this X Y h

theorem repl {φ : O → O → Prop} {ψ : O → Prop} (hφ : Dfn S (fun s _ => φ (s 0) (s 1)))
    (hψ : Dfn S (fun s _ => ψ (s 0))) (l : O) (h1 : ∀ x, ψ x → ∃ y, y < l ∧ φ x y)
    (h2 : ∀ a b c d, φ a b → φ c d → (a = c ↔ b = d)) : ∃ k, ∀ x, ψ x → x < k := by
  have := M.neO; have := M.neK
  obtain ⟨p, e, t, hp⟩ := env2 hφ
  obtain ⟨q, e', t', hq⟩ := env1 hψ
  let m : ℕ → O := scons l (fun i => if i % 2 = 0 then e (i/2) else e' (i/2))
  let n : ℕ → K := fun i => if i % 2 = 0 then t (i/2) else t' (i/2)
  let f : ℕ → ℕ := fun i => match i with | 0 => 0 | 1 => 1 | i+2 => 2*i+1+2
  let g : ℕ → ℕ := up (fun i => 2*i+1+1)
  have ht : n ∘ (fun i => 2*i) = t := by funext i; simp [n]
  have ht' : n ∘ (fun i => 2*i+1) = t' := by
    funext i
    have h1 : (2*i+1) % 2 = 1 := by omega
    have h2 : (2*i+1) / 2 = i := by omega
    simp [n, h1, h2]
  have hp' : ∀ x y, φ x y ↔ S.sat (scons x (scons y m)) n (p.ren f (fun i => 2*i)) := by
    intro x y
    rw [hp, sat_ren, ht]
    have : scons x (scons y m) ∘ f = scons x (scons y e) := by
      funext i
      rcases i with _ | _ | i
      · rfl
      · rfl
      · simp [f, m]
    rw [this]
  have hq' : ∀ x, ψ x ↔ S.sat (scons x m) n (q.ren g (fun i => 2*i+1)) := by
    intro x
    rw [hq, sat_ren, ht', scons_up]
    have : m ∘ (fun i => 2*i+1+1) = e' := by
      funext i
      have h1 : (2*i+1) % 2 = 1 := by omega
      have h2 : (2*i+1) / 2 = i := by omega
      simp [m, h1, h2]
    rw [this]
  have := M.ax _ (.replacement (p.ren f (fun i => 2*i)) (q.ren g (fun i => 2*i+1))) m n
  simp only [Ax.replacement, sat_imp, sat_exO, sat_and, sat_allO, sat_lt, tm_var, sat_iff,
    sat_eq, M.lt_iff] at this
  have r1 : ∀ x y, S.sat (scons y (scons x m)) n ((p.ren f (fun i => 2*i)).ren
      (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+2) id) ↔ φ x y := by
    intro x y
    rw [sat_ren, hp']
    have : scons y (scons x m) ∘ (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+2)
        = scons x (scons y m) := by funext i; rcases i with _ | _ | i <;> rfl
    rw [this]; rfl
  have r2 : ∀ a b c d, S.sat (scons d (scons c (scons b (scons a m)))) n
      ((p.ren f (fun i => 2*i)).ren
      (fun n => match n with | 0 => 3 | 1 => 2 | n+2 => n+4) id) ↔ φ a b := by
    intro a b c d
    rw [sat_ren, hp']
    have : scons d (scons c (scons b (scons a m))) ∘
        (fun n => match n with | 0 => 3 | 1 => 2 | n+2 => n+4)
        = scons a (scons b m) := by funext i; rcases i with _ | _ | i <;> rfl
    rw [this]; rfl
  have r3 : ∀ a b c d, S.sat (scons d (scons c (scons b (scons a m)))) n
      ((p.ren f (fun i => 2*i)).ren
      (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+4) id) ↔ φ c d := by
    intro a b c d
    rw [sat_ren, hp']
    have : scons d (scons c (scons b (scons a m))) ∘
        (fun n => match n with | 0 => 1 | 1 => 0 | n+2 => n+4)
        = scons c (scons d m) := by funext i; rcases i with _ | _ | i <;> rfl
    rw [this]; rfl
  have r4 : ∀ k x, S.sat (scons x (scons k m)) n ((q.ren g (fun i => 2*i+1)).ren (up (·+1)) id)
      ↔ ψ x := by
    intro k x
    rw [sat_ren, hq', scons_up]; rfl
  simp only [r4] at this
  obtain ⟨k, hk⟩ := this ⟨fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h1 x ((hq' x).2 hx)
    exact ⟨y, hy, (r1 x y).2 hxy⟩, fun a b c d hab hcd =>
      h2 a b c d ((r2 a b c d).1 hab) ((r3 a b c d).1 hcd)⟩
  exact ⟨k, hk⟩

/-! ### Zero, successor, limits -/
theorem ex_gt (x : O) : ∃ y, x < y := by
  have := M.neK
  have := M.ax _ .noLargest (fun _ => x) (fun _ => Classical.arbitrary K)
  simp only [Ax.noLargest, sat_allO, sat_exO, sat_lt, tm_var, M.lt_iff] at this
  exact this x

theorem ex_zero : ∃ z : O, ∀ y, z ≤ y := by
  obtain ⟨x⟩ := M.neO
  obtain ⟨a, _, h⟩ := least S (P := fun _ => True) (Dfn.const _) ⟨x, trivial⟩
  exact ⟨a, fun y => h y trivial⟩
omit M in
theorem isZero_iff [OrdModel S] {z : O} : S.IsZero z ↔ ∀ y, z ≤ y := by
  simp [Str.IsZero, OrdModel.lt_iff]

theorem ex_succ (x : O) : ∃ y, x < y ∧ ∀ z, x < z → y ≤ z :=
  least S (by dfn) (ex_gt S x)

/-- the least ordinal -/
noncomputable def zer : O := (ex_zero S).choose
/-- the next ordinal -/
noncomputable def sc (x : O) : O := (ex_succ S x).choose

theorem zer_le (y : O) : zer S ≤ y := (ex_zero S).choose_spec y
theorem lt_sc (x : O) : x < sc S x := (ex_succ S x).choose_spec.1
variable {S}
theorem sc_le {x y : O} (h : x < y) : sc S x ≤ y := (ex_succ S x).choose_spec.2 y h
theorem lt_sc_iff {x y : O} : x < sc S y ↔ x ≤ y :=
  ⟨fun h => not_lt.1 fun h' => absurd (sc_le (S := S) h') (not_le.2 h),
   fun h => lt_of_le_of_lt h (lt_sc S y)⟩
theorem sc_le_iff {x y : O} : sc S x ≤ y ↔ x < y :=
  ⟨fun h => lt_of_lt_of_le (lt_sc S x) h, sc_le⟩
theorem sc_lt_sc {x y : O} : sc S x < sc S y ↔ x < y := by rw [lt_sc_iff, sc_le_iff]
theorem sc_inj {x y : O} (h : sc S x = sc S y) : x = y :=
  le_antisymm (lt_sc_iff.1 (h ▸ lt_sc S x)) (lt_sc_iff.1 (h ▸ lt_sc S y))
theorem isZero_zer {z : O} : S.IsZero z ↔ z = zer S := by
  rw [isZero_iff]
  exact ⟨fun h => le_antisymm (h _) (zer_le S _), fun h y => h ▸ zer_le S y⟩
theorem isSucc_sc {x y : O} : S.IsSucc x y ↔ y = sc S x := by
  simp only [Str.IsSucc, M.lt_iff, not_lt]
  exact ⟨fun h => le_antisymm (h.2 _ (lt_sc S x)) (sc_le h.1),
    fun h => h ▸ ⟨lt_sc S x, fun z hz => sc_le hz⟩⟩
theorem isLim_iff {l : O} : S.IsLim l ↔ zer S < l ∧ ∀ r, r < l → sc S r < l := by
  simp only [Str.IsLim, M.lt_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    refine ⟨lt_of_le_of_lt (zer_le S k) hk, fun r hr => ?_⟩
    obtain ⟨q, h1, h2⟩ := h r hr
    exact lt_of_le_of_lt (sc_le h1) h2
  · rintro ⟨h, h'⟩
    exact ⟨⟨_, h⟩, fun r hr => ⟨_, lt_sc S r, h' r hr⟩⟩
theorem pos_iff {x : O} : zer S < x ↔ x ≠ zer S :=
  ⟨fun h => h.ne', fun h => lt_of_le_of_ne (zer_le S x) h.symm⟩
theorem cases3 (x : O) : x = zer S ∨ (∃ y, x = sc S y) ∨ S.IsLim x := by
  by_cases h0 : x = zer S
  · exact .inl h0
  by_cases h : ∃ y, x = sc S y
  · exact .inr (.inl h)
  refine .inr (.inr (isLim_iff.2 ⟨pos_iff.2 h0, fun r hr => ?_⟩))
  exact lt_of_le_of_ne (sc_le hr) fun e => h ⟨r, e.symm⟩
theorem DfO.sc {f : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) :
    DfO S (fun s t => sc S (f s t)) :=
  DfO.app1 (F := InfArith.sc S) (((Dfn.ofFm (F.isSucc (.var 1) (.var 0)))).congr
    fun s t => by simp [isSucc_sc]) hf
end
theorem DfnRule.InfArith.sc [OrdModel S] {f : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) :
    DfO S (fun s t => sc S (f s t)) := DfO.sc hf

section
variable (S) [M : OrdModel S]
include M
/-- transfinite induction in three cases -/
theorem ind3 {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) (h0 : P (zer S))
    (h1 : ∀ x, P x → P (sc S x)) (h2 : ∀ l, S.IsLim l → (∀ x, x < l → P x) → P l) (x : O) :
    P x := by
  refine ind S hP (fun x ih => ?_) x
  rcases cases3 (S := S) x with rfl | ⟨y, rfl⟩ | h
  · exact h0
  · exact h1 y (ih y (lt_sc S y))
  · exact h2 x h ih

theorem ex_om : ∃ w : O, S.IsLim w ∧ ∀ l, S.IsLim l → w ≤ l := by
  have := M.neO; have := M.neK
  refine least S (by dfn) ?_
  have := M.ax _ .infinity (fun _ => Classical.arbitrary O) (fun _ => Classical.arbitrary K)
  simpa [Ax.infinity] using this
/-- the least limit -/
noncomputable def om : O := (ex_om S).choose
theorem om_lim : S.IsLim (om S) := (ex_om S).choose_spec.1
theorem om_le {l : O} (h : S.IsLim l) : om S ≤ l := (ex_om S).choose_spec.2 l h
theorem zer_lt_om : zer S < om S := (isLim_iff.1 (om_lim S)).1
theorem sc_lt_om {n : O} (h : n < om S) : sc S n < om S := (isLim_iff.1 (om_lim S)).2 n h
/-- induction over the finite ordinals -/
theorem indω {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) (h0 : P (zer S))
    (h1 : ∀ x, x < om S → P x → P (sc S x)) (n : O) (hn : n < om S) : P n := by
  refine ind3 S (P := fun n => n < om S → P n) (by dfn) (fun _ => h0) (fun x hx h => ?_)
    (fun l hl _ h => absurd (om_le S hl) (not_le.2 h)) n hn
  have : x < om S := lt_trans (lt_sc S x) h
  exact h1 x this (hx this)
end
end InfArith
