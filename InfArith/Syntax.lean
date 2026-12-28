import InfArith.Definitions
import InfArith.Calculus.Completeness

/-!
# The two-sorted language of infinite arithmetic

Ordinals and classes are separate sorts. Variables are de Bruijn indices, one
supply for each sort. `val X` is the ordinal denoted by a class; only its values
at numerals are constrained by the axioms.
-/
namespace InfArith
universe u

@[simp] theorem scons_zero {α : Type u} (x : α) (s : ℕ → α) : scons x s 0 = x := rfl
@[simp] theorem scons_one {α : Type u} (x : α) (s : ℕ → α) : scons x s 1 = s 0 := rfl
@[simp] theorem scons_succ {α : Type u} (x : α) (s : ℕ → α) (n : ℕ) :
    scons x s (n+1) = s n := rfl

namespace Fm
end Fm

variable {O K : Type u} (S : Str O K)

variable {S} {s : ℕ → O} {t : ℕ → K}

section sat
open Fm
@[simp] theorem tm_var (i) : S.tm s t (.var i) = s i := rfl
@[simp] theorem tm_add (a b) : S.tm s t (.add a b) = S.add (S.tm s t a) (S.tm s t b) := rfl
@[simp] theorem tm_mul (a b) : S.tm s t (.mul a b) = S.mul (S.tm s t a) (S.tm s t b) := rfl
@[simp] theorem tm_val (X) : S.tm s t (.val X) = S.val (t X) := rfl
@[simp] theorem sat_lt (a b) : S.sat s t (.lt a b) ↔ S.lt (S.tm s t a) (S.tm s t b) := by simp only [Str.sat]
@[simp] theorem sat_eq (a b) : S.sat s t (.eq a b) ↔ S.tm s t a = S.tm s t b := by simp only [Str.sat]
@[simp] theorem sat_mem (a X) : S.sat s t (.mem a X) ↔ S.mem (S.tm s t a) (t X) := by simp only [Str.sat]
@[simp] theorem sat_ceq (X Y) : S.sat s t (.ceq X Y) ↔ t X = t Y := by simp only [Str.sat]
@[simp] theorem sat_bot : S.sat s t .bot ↔ False := by simp only [Str.sat]
@[simp] theorem sat_imp (p q) : S.sat s t (.imp p q) ↔ (S.sat s t p → S.sat s t q) := by simp only [Str.sat]
@[simp] theorem sat_allO (p) : S.sat s t (.allO p) ↔ ∀ x, S.sat (scons x s) t p := by simp only [Str.sat]
@[simp] theorem sat_allC (p) : S.sat s t (.allC p) ↔ ∀ X, S.sat s (scons X t) p := by simp only [Str.sat]
@[simp] theorem sat_neg (p) : S.sat s t (neg p) ↔ ¬ S.sat s t p := by simp only [Fm.neg, sat_imp, sat_bot, Not]
@[simp] theorem sat_and (p q) : S.sat s t (Fm.and p q) ↔ (S.sat s t p ∧ S.sat s t q) := by
  simp [Fm.and]
@[simp] theorem sat_or (p q) : S.sat s t (Fm.or p q) ↔ (S.sat s t p ∨ S.sat s t q) := by
  simp [Fm.or]; tauto
@[simp] theorem sat_iff (p q) : S.sat s t (Fm.iff p q) ↔ (S.sat s t p ↔ S.sat s t q) := by
  simp [Fm.iff]; tauto
@[simp] theorem sat_exO (p) : S.sat s t (exO p) ↔ ∃ x, S.sat (scons x s) t p := by
  simp [exO]
@[simp] theorem sat_exC (p) : S.sat s t (exC p) ↔ ∃ X, S.sat s (scons X t) p := by
  simp [exC]

theorem tm_ren (f g : ℕ → ℕ) (a : Tm) :
    S.tm s t (a.ren f g) = S.tm (s ∘ f) (t ∘ g) a := by
  induction a <;> simp_all [Tm.ren]

theorem scons_up {α : Type u} (x : α) (s : ℕ → α) (f : ℕ → ℕ) :
    scons x s ∘ up f = scons x (s ∘ f) := by
  funext n; cases n <;> rfl

theorem sat_ren (p : Fm) : ∀ (f g : ℕ → ℕ) (s : ℕ → O) (t : ℕ → K),
    S.sat s t (p.ren f g) ↔ S.sat (s ∘ f) (t ∘ g) p := by
  induction p with
  | lt a b => intro f g s t; simp [Fm.ren, tm_ren]
  | eq a b => intro f g s t; simp [Fm.ren, tm_ren]
  | mem a X => intro f g s t; simp [Fm.ren, tm_ren]
  | ceq X Y => intro f g s t; simp [Fm.ren]
  | bot => intro f g s t; simp [Fm.ren]
  | imp p q hp hq => intro f g s t; simp [Fm.ren, hp, hq]
  | allO p hp => intro f g s t; simp [Fm.ren, hp, scons_up]
  | allC p hp => intro f g s t; simp [Fm.ren, hp, scons_up]

@[simp] theorem tm_lift1 (x : O) (a : Tm) : S.tm (scons x s) t (a.lift 1) = S.tm s t a := by
  rw [Tm.lift, tm_ren]; rfl
@[simp] theorem tm_lift2 (x y : O) (a : Tm) :
    S.tm (scons x (scons y s)) t (a.lift 2) = S.tm s t a := by
  rw [Tm.lift, tm_ren]; rfl
@[simp] theorem tm_lift3 (x y z : O) (a : Tm) :
    S.tm (scons x (scons y (scons z s))) t (a.lift 3) = S.tm s t a := by
  rw [Tm.lift, tm_ren]; rfl
@[simp] theorem tm_liftC (X : K) (a : Tm) : S.tm s (scons X t) a.liftC = S.tm s t a := by
  rw [Tm.liftC, tm_ren]; rfl
end sat
end InfArith
