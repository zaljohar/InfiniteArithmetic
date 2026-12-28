import InfArith.Axioms

/-!
# Definability

`Dfn S P` says that `P`, a property of environments, is given by a formula with
parameters. The `dfn` tactic proves such statements by following the shape of `P`.
It is used at every appeal to a schema, so only definable instances are used.
-/
namespace InfArith
universe u
variable {O K : Type u} {S : Str O K}

def res {α : Type u} (a : ℕ → ℕ ⊕ α) (s : ℕ → α) : ℕ → α := fun i => (a i).elim s id

variable (S) in
def Dfn (P : (ℕ → O) → (ℕ → K) → Prop) : Prop :=
  ∃ (φ : Fm) (a : ℕ → ℕ ⊕ O) (b : ℕ → ℕ ⊕ K), ∀ s t, P s t ↔ S.sat (res a s) (res b t) φ

/-- separate the variables below a new binder -/
theorem res_split {α : Type u} (a : ℕ → ℕ ⊕ α) : ∃ (f : ℕ → ℕ) (a' : ℕ → ℕ ⊕ α),
    ∀ x s, res a (scons x s) = scons x (res a' s) ∘ f := by
  refine ⟨fun i => match a i with | .inl 0 => 0 | _ => i+1,
    fun i => match a i with | .inl (k+1) => .inl k | .inl 0 => .inl 0 | .inr c => .inr c, ?_⟩
  intro x s
  funext i
  simp only [res, Function.comp]
  rcases h : a i with (_ | k) | c <;> simp [scons, res, h]

theorem res_split2 {α : Type u} (a : ℕ → ℕ ⊕ α) : ∃ (f : ℕ → ℕ) (a' : ℕ → ℕ ⊕ α),
    ∀ x y s, res a (scons x (scons y s)) = scons x (scons y (res a' s)) ∘ f := by
  obtain ⟨f, a', h⟩ := res_split a
  obtain ⟨g, a'', h'⟩ := res_split a'
  refine ⟨up g ∘ f, a'', fun x y s => ?_⟩
  rw [h, h', ← scons_up, Function.comp_assoc]

theorem res_pair {α : Type u} (a a' : ℕ → ℕ ⊕ α) : ∃ (f g : ℕ → ℕ) (c : ℕ → ℕ ⊕ α),
    ∀ s, res a s = res c s ∘ f ∧ res a' s = res c s ∘ g := by
  refine ⟨fun i => 2*i, fun i => 2*i+1, fun i => if i % 2 = 0 then a (i/2) else a' (i/2), ?_⟩
  intro s
  constructor <;> funext i
  · simp [res]
  · have h1 : (2*i+1) % 2 = 1 := by omega
    have h2 : (2*i+1) / 2 = i := by omega
    simp [res, h1, h2]

namespace Dfn
variable {P Q : (ℕ → O) → (ℕ → K) → Prop}

theorem congr (h : Dfn S P) (e : ∀ s t, Q s t ↔ P s t) : Dfn S Q := by
  obtain ⟨φ, a, b, hp⟩ := h
  exact ⟨φ, a, b, fun s t => (e s t).trans (hp s t)⟩

theorem imp (hp : Dfn S P) (hq : Dfn S Q) : Dfn S (fun s t => P s t → Q s t) := by
  obtain ⟨φ, a, b, hp⟩ := hp
  obtain ⟨ψ, a', b', hq⟩ := hq
  obtain ⟨f, g, c, hc⟩ := res_pair a a'
  obtain ⟨f', g', d, hd⟩ := res_pair b b'
  refine ⟨.imp (φ.ren f f') (ψ.ren g g'), c, d, fun s t => ?_⟩
  show (P s t → Q s t) ↔ _
  rw [sat_imp, sat_ren, sat_ren, hp, hq, (hc s).1, (hc s).2, (hd t).1, (hd t).2]

theorem all {P : (ℕ → O) → (ℕ → K) → O → Prop}
    (h : Dfn S (fun s t => P (fun n => s (n+1)) t (s 0))) : Dfn S (fun s t => ∀ x, P s t x) := by
  obtain ⟨φ, a, b, hp⟩ := h
  obtain ⟨f, a', hf⟩ := res_split a
  refine ⟨.allO (φ.ren f id), a', b, fun s t => ?_⟩
  rw [sat_allO]
  refine forall_congr' fun x => ?_
  rw [sat_ren, ← hf]
  exact hp (scons x s) t

theorem allC {P : (ℕ → O) → (ℕ → K) → K → Prop}
    (h : Dfn S (fun s t => P s (fun n => t (n+1)) (t 0))) : Dfn S (fun s t => ∀ x, P s t x) := by
  obtain ⟨φ, a, b, hp⟩ := h
  obtain ⟨f, b', hf⟩ := res_split b
  refine ⟨.allC (φ.ren id f), a, b', fun s t => ?_⟩
  rw [sat_allC]
  refine forall_congr' fun x => ?_
  rw [sat_ren, ← hf]
  exact hp s (scons x t)

theorem const (p : Prop) : Dfn S (fun _ _ => p) := by
  by_cases h : p
  · exact ⟨.imp .bot .bot, fun i => .inl i, fun i => .inl i, by simp [h]⟩
  · exact ⟨.bot, fun i => .inl i, fun i => .inl i, by simp [h]⟩

theorem not (hp : Dfn S P) : Dfn S (fun s t => ¬ P s t) := imp hp (const False)
theorem and (hp : Dfn S P) (hq : Dfn S Q) : Dfn S (fun s t => P s t ∧ Q s t) :=
  (not (imp hp (not hq))).congr fun s t => by tauto
theorem or (hp : Dfn S P) (hq : Dfn S Q) : Dfn S (fun s t => P s t ∨ Q s t) :=
  (imp (not hp) hq).congr fun s t => by tauto
theorem iff (hp : Dfn S P) (hq : Dfn S Q) : Dfn S (fun s t => P s t ↔ Q s t) :=
  (and (imp hp hq) (imp hq hp)).congr fun s t => by tauto
theorem ex {P : (ℕ → O) → (ℕ → K) → O → Prop}
    (h : Dfn S (fun s t => P (fun n => s (n+1)) t (s 0))) : Dfn S (fun s t => ∃ x, P s t x) :=
  (not (all (P := fun s t x => ¬ P s t x) (not h))).congr fun s t => by simp
theorem exC {P : (ℕ → O) → (ℕ → K) → K → Prop}
    (h : Dfn S (fun s t => P s (fun n => t (n+1)) (t 0))) : Dfn S (fun s t => ∃ x, P s t x) :=
  (not (allC (P := fun s t x => ¬ P s t x) (not h))).congr fun s t => by simp

/-- any single formula, read at the first variables -/
theorem ofFm (φ : Fm) : Dfn S (fun s t => S.sat s t φ) :=
  ⟨φ, fun i => .inl i, fun i => .inl i, fun _ _ => Iff.rfl⟩
end Dfn

/-- definable ordinal-valued functions of the environment -/
def DfO (S : Str O K) (f : (ℕ → O) → (ℕ → K) → O) : Prop :=
  Dfn S (fun s t => s 0 = f (fun n => s (n+1)) t)
/-- class-valued expressions: a variable or a parameter -/
def DfK (S : Str O K) (f : (ℕ → O) → (ℕ → K) → K) : Prop :=
  Dfn S (fun s t => t 0 = f s (fun n => t (n+1)))

theorem DfO.var (n : ℕ) : DfO S (fun s _ => s n) := by
  exact (Dfn.ofFm (S := S) (.eq (.var 0) (.var (n+1)))).congr fun s t => by simp
theorem DfO.const (c : O) : DfO S (fun _ _ => c) :=
  ⟨.eq (.var 0) (.var 1), fun i => if i = 0 then .inl 0 else .inr c, fun i => .inl i,
    fun s t => by simp [res]⟩
theorem DfK.var (n : ℕ) : DfK S (fun _ t => t n) := by
  exact (Dfn.ofFm (S := S) (.ceq 0 (n+1))).congr fun s t => by simp
theorem DfK.const (c : K) : DfK S (fun _ _ => c) :=
  ⟨.ceq 0 1, fun i => .inl i, fun i => if i = 0 then .inl 0 else .inr c,
    fun s t => by simp [res]⟩

/-! Substitution of definable expressions into a definable relation. -/
theorem Dfn.ren {P : (ℕ → O) → (ℕ → K) → Prop} (h : Dfn S P) (f g : ℕ → ℕ) :
    Dfn S (fun s t => P (fun n => s (f n)) (fun n => t (g n))) := by
  obtain ⟨φ, a, b, h⟩ := h
  refine ⟨φ, fun i => (a i).map f id, fun i => (b i).map g id, fun s t => ?_⟩
  refine (h _ _).trans ?_
  have e1 : res a (fun n => s (f n)) = res (fun i => (a i).map f id) s := by
    funext i; simp only [res]; cases a i <;> rfl
  have e2 : res b (fun n => t (g n)) = res (fun i => (b i).map g id) t := by
    funext i; simp only [res]; cases b i <;> rfl
  rw [e1, e2]

theorem Dfn.app1 {R : O → Prop} (h : Dfn S (fun s _ => R (s 0)))
    {f} (hf : DfO S f) : Dfn S (fun s t => R (f s t)) :=
  (Dfn.ex (P := fun s t x => x = f s t ∧ R x) (hf.and h)).congr fun s t => by simp
theorem Dfn.app2 {R : O → O → Prop} (h : Dfn S (fun s _ => R (s 0) (s 1)))
    {f g} (hf : DfO S f) (hg : DfO S g) : Dfn S (fun s t => R (f s t) (g s t)) := by
  refine (Dfn.ex (P := fun s t x => x = g s t ∧ ∃ y, y = f s t ∧ R y x)
    (hg.and (Dfn.ex (P := fun s t y => y = f (fun n => s (n+1)) t ∧ R y (s 0)) (.and ?_ h)))).congr
    fun s t => by simp
  exact hf.ren (fun n => match n with | 0 => 0 | n+1 => n+2) id
theorem Dfn.app3 {R : O → O → O → Prop} (h : Dfn S (fun s _ => R (s 0) (s 1) (s 2)))
    {f g k} (hf : DfO S f) (hg : DfO S g) (hk : DfO S k) :
    Dfn S (fun s t => R (f s t) (g s t) (k s t)) := by
  refine (Dfn.ex (P := fun s t x => x = k s t ∧ ∃ y, y = g s t ∧ ∃ z, z = f s t ∧ R z y x)
    (hk.and (Dfn.ex (P := fun s t y => y = g (fun n => s (n+1)) t ∧
        ∃ z, z = f (fun n => s (n+1)) t ∧ R z y (s 0)) (.and ?_
      (Dfn.ex (P := fun s t z => z = f (fun n => s (n+1+1)) t ∧ R z (s 0) (s 1)) (.and ?_ h)))))).congr
    fun s t => by simp
  · exact hg.ren (fun n => match n with | 0 => 0 | n+1 => n+2) id
  · exact hf.ren (fun n => match n with | 0 => 0 | n+1 => n+3) id
/-- relations with a class argument -/
theorem Dfn.appC {R : K → O → Prop} (h : Dfn S (fun s t => R (t 0) (s 0)))
    {X f} (hX : DfK S X) (hf : DfO S f) : Dfn S (fun s t => R (X s t) (f s t)) := by
  refine (Dfn.exC (P := fun s t Y => Y = X s t ∧ ∃ y, y = f s t ∧ R Y y)
    (hX.and (Dfn.ex (P := fun s t y => y = f s (fun n => t (n+1)) ∧ R (t 0) y) (.and ?_ h)))).congr
    fun s t => by simp
  exact hf.ren id (·+1)
theorem Dfn.appC2 {R : K → O → O → Prop} (h : Dfn S (fun s t => R (t 0) (s 0) (s 1)))
    {X f g} (hX : DfK S X) (hf : DfO S f) (hg : DfO S g) :
    Dfn S (fun s t => R (X s t) (f s t) (g s t)) := by
  refine (Dfn.exC (P := fun s t Y => Y = X s t ∧ ∃ x, x = g s t ∧ ∃ y, y = f s t ∧ R Y y x)
    (hX.and (Dfn.ex (P := fun s t x => x = g s (fun n => t (n+1)) ∧
        ∃ y, y = f s (fun n => t (n+1)) ∧ R (t 0) y x) (.and ?_
      (Dfn.ex (P := fun s t y => y = f (fun n => s (n+1)) (fun n => t (n+1)) ∧ R (t 0) y (s 0))
        (.and ?_ h)))))).congr fun s t => by simp
  · exact hg.ren id (·+1)
  · exact hf.ren (fun n => match n with | 0 => 0 | n+1 => n+2) (·+1)

/-- a definable function applied to definable arguments -/
theorem DfO.app1 {F : O → O} (h : DfO S (fun s _ => F (s 0))) {f} (hf : DfO S f) :
    DfO S (fun s t => F (f s t)) :=
  Dfn.app2 (R := fun x y => x = F y) h (DfO.var 0)
    (hf.ren (fun n => match n with | 0 => 0 | n+1 => n+2) id)
theorem DfO.app2 {F : O → O → O} (h : DfO S (fun s _ => F (s 0) (s 1))) {f g}
    (hf : DfO S f) (hg : DfO S g) : DfO S (fun s t => F (f s t) (g s t)) :=
  Dfn.app3 (R := fun x y z => x = F y z) h (DfO.var 0)
    (hf.ren (fun n => match n with | 0 => 0 | n+1 => n+2) id)
    (hg.ren (fun n => match n with | 0 => 0 | n+1 => n+2) id)
theorem DfO.val {X} (hX : DfK S X) : DfO S (fun s t => S.val (X s t)) := by
  have h : Dfn S (fun s t => s 0 = S.val (t 0)) :=
    (Dfn.ofFm (S := S) (.eq (.var 0) (.val 0))).congr fun s t => by simp
  exact Dfn.appC (R := fun X x => x = S.val X) h
    (hX.ren (·+1) id) (DfO.var 0)

section prim
variable {f g k : (ℕ → O) → (ℕ → K) → O} {X Y : (ℕ → O) → (ℕ → K) → K}
theorem Dfn.eq (hf : DfO S f) (hg : DfO S g) : Dfn S (fun s t => f s t = g s t) :=
  Dfn.app2 (R := (· = ·)) ((Dfn.ofFm (.eq (.var 0) (.var 1))).congr fun s t => by simp) hf hg
theorem Dfn.lt (hf : DfO S f) (hg : DfO S g) : Dfn S (fun s t => S.lt (f s t) (g s t)) :=
  Dfn.app2 (R := S.lt) ((Dfn.ofFm (.lt (.var 0) (.var 1))).congr fun s t => by simp) hf hg
theorem Dfn.mem (hf : DfO S f) (hX : DfK S X) : Dfn S (fun s t => S.mem (f s t) (X s t)) :=
  Dfn.appC (R := fun X x => S.mem x X)
    ((Dfn.ofFm (.mem (.var 0) 0)).congr fun s t => by simp) hX hf
theorem DfO.add (hf : DfO S f) (hg : DfO S g) : DfO S (fun s t => S.add (f s t) (g s t)) :=
  DfO.app2 (F := S.add) ((Dfn.ofFm (.eq (.var 0) (.add (.var 1) (.var 2)))).congr
    fun s t => by simp) hf hg
theorem DfO.mul (hf : DfO S f) (hg : DfO S g) : DfO S (fun s t => S.mul (f s t) (g s t)) :=
  DfO.app2 (F := S.mul) ((Dfn.ofFm (.eq (.var 0) (.mul (.var 1) (.var 2)))).congr
    fun s t => by simp) hf hg
theorem Dfn.isLim (hf : DfO S f) : Dfn S (fun s t => S.IsLim (f s t)) :=
  Dfn.app1 (R := S.IsLim) ((Dfn.ofFm (F.isLim (.var 0))).congr fun s t => by simp) hf
theorem Dfn.isPair (hf : DfO S f) (hg : DfO S g) (hk : DfO S k) :
    Dfn S (fun s t => S.IsPair (f s t) (g s t) (k s t)) :=
  Dfn.app3 (R := S.IsPair) ((Dfn.ofFm (F.isPair (.var 0) (.var 1) (.var 2))).congr
    fun s t => by simp) hf hg hk
theorem Dfn.bit0 (hX : DfK S X) (hf : DfO S f) : Dfn S (fun s t => S.Bit0 (X s t) (f s t)) :=
  Dfn.appC (R := S.Bit0) ((Dfn.ofFm (F.bit0 0 (.var 0))).congr fun s t => by simp) hX hf
theorem Dfn.bit1 (hX : DfK S X) (hf : DfO S f) : Dfn S (fun s t => S.Bit1 (X s t) (f s t)) :=
  Dfn.appC (R := S.Bit1) ((Dfn.ofFm (F.bit1 0 (.var 0))).congr fun s t => by simp) hX hf
theorem Dfn.isNum (hX : DfK S X) (hf : DfO S f) : Dfn S (fun s t => S.IsNum (X s t) (f s t)) :=
  Dfn.appC (R := S.IsNum) ((Dfn.ofFm (F.isNum 0 (.var 0))).congr fun s t => by simp) hX hf
theorem Dfn.e (hf : DfO S f) (hg : DfO S g) : Dfn S (fun s t => S.E (f s t) (g s t)) :=
  Dfn.app2 (R := S.E) ((Dfn.ofFm (F.e 0 1)).congr fun s t => by simp) hf hg
end prim

theorem Dfn.ne {f g : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) (hg : DfO S g) :
    Dfn S (fun s t => f s t ≠ g s t) := (Dfn.eq hf hg).not

/-- Rules for further constants are found by name: the rule for `c` is `DfnRule.c`. -/
def DfnRule.doc : Unit := ()

open Lean Meta Elab Tactic in
/-- Proves definability by recursion on the shape of the goal, choosing the rule
from the head symbol. It only applies the lemmas above. -/
partial def dfnGo (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let ty ← Core.betaReduce (← instantiateMVars (← g.getType))
  let g ← g.change ty
  if ← withReducible g.assumptionCore then return []
  let isO := ty.isAppOf ``DfO
  let isP := ty.isAppOf ``Dfn
  let isK := ty.isAppOf ``DfK
  unless isO || isP || isK do return [g]
  let args := ty.getAppArgs
  let tyO := args[0]!
  let use (n : Name) : MetaM (List MVarId) := do
    let gs ← g.apply (← mkConstWithFreshMVarLevels n)
    return (← gs.mapM dfnGo).flatten
  lambdaBoundedTelescope args.back! 2 fun xs body => do
    unless body.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) do
      return ← use (if isP then ``Dfn.const else if isO then ``DfO.const else ``DfK.const)
    let h := body.getAppFn
    if xs.contains h then return ← use (if isO then ``DfO.var else ``DfK.var)
    if let .forallE _ d b _ := body then
      if b.hasLooseBVars || !(← isProp d) then
        return ← use (if ← isDefEq d tyO then ``Dfn.all else ``Dfn.allC)
      else return ← use ``Dfn.imp
    if let .const c _ := h then
      if c == ``Exists then
        return ← use (if ← isDefEq body.getAppArgs[0]! tyO then ``Dfn.ex else ``Dfn.exC)
      let tbl : List (Name × Name) := [(``And, ``Dfn.and), (``Or, ``Dfn.or), (``Iff, ``Dfn.iff),
        (``Not, ``Dfn.not), (``Eq, ``Dfn.eq), (``Ne, ``Dfn.ne), (``Str.lt, ``Dfn.lt),
        (``Str.mem, ``Dfn.mem), (``Str.IsLim, ``Dfn.isLim), (``Str.IsPair, ``Dfn.isPair),
        (``Str.Bit0, ``Dfn.bit0), (``Str.Bit1, ``Dfn.bit1), (``Str.IsNum, ``Dfn.isNum),
        (``Str.E, ``Dfn.e), (``Str.add, ``DfO.add), (``Str.mul, ``DfO.mul), (``Str.val, ``DfO.val)]
      if let some r := tbl.lookup c then return ← use r
      let r := `InfArith.DfnRule ++ c
      if (← getEnv).contains r then return ← use r
    if h.isFVar then
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          for r in [``Dfn.app1, ``Dfn.app2, ``Dfn.app3, ``DfO.app1, ``DfO.app2] do
            let st ← saveState
            try
              let gs ← withReducible do g.apply (← mkAppM r #[d.toExpr])
              return (← gs.mapM dfnGo).flatten
            catch _ => st.restore
    return [g]

open Lean Elab Tactic in
elab "dfn" : tactic => liftMetaTactic dfnGo
end InfArith
