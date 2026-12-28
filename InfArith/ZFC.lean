import InfArith.Definitions
import InfArith.Axioms

/-!
# ZFC in the language of `∈` and `=`

Variables are de Bruijn indices. The schemas range over all formulas; every
variable not mentioned is a parameter.
-/
namespace InfArith
universe u

namespace SFm
end SFm

section
variable {M : Type u} {E : M → M → Prop} {s : ℕ → M}
namespace SFm
@[simp] theorem sat_mem (i j) : sat E s (.mem i j) ↔ E (s i) (s j) := by simp only [sat]
@[simp] theorem sat_eq (i j) : sat E s (.eq i j) ↔ s i = s j := by simp only [sat]
@[simp] theorem sat_bot : sat E s .bot ↔ False := by simp only [sat]
@[simp] theorem sat_imp (p q) : sat E s (.imp p q) ↔ (sat E s p → sat E s q) := by simp only [sat]
@[simp] theorem sat_all (p) : sat E s (.all p) ↔ ∀ x, sat E (scons x s) p := by simp only [sat]
@[simp] theorem sat_neg (p) : sat E s (neg p) ↔ ¬ sat E s p := by simp only [neg, sat_imp, sat_bot, Not]
@[simp] theorem sat_and (p q) : sat E s (SFm.and p q) ↔ (sat E s p ∧ sat E s q) := by simp [SFm.and]
@[simp] theorem sat_or (p q) : sat E s (SFm.or p q) ↔ (sat E s p ∨ sat E s q) := by
  simp [SFm.or]; tauto
@[simp] theorem sat_iff (p q) : sat E s (SFm.iff p q) ↔ (sat E s p ↔ sat E s q) := by
  simp [SFm.iff]; tauto
@[simp] theorem sat_ex (p) : sat E s (ex p) ↔ ∃ x, sat E (scons x s) p := by simp [ex]
theorem sat_ren (p : SFm) : ∀ (f : ℕ → ℕ) (s : ℕ → M), sat E s (p.ren f) ↔ sat E (s ∘ f) p := by
  induction p with
  | mem i j => intro f s; simp [ren]
  | eq i j => intro f s; simp [ren]
  | bot => intro f s; simp [ren]
  | imp p q hp hq => intro f s; simp [ren, hp, hq]
  | all p hp => intro f s; simp [ren, hp, scons_up]
end SFm
end

namespace ZF
open SFm
end ZF

theorem sat_interp {O K : Type u} (S : Str O K) (φ : SFm) : ∀ (s : ℕ → O) (t : ℕ → K),
    S.sat s t φ.interp ↔ φ.sat S.E s := by
  induction φ with
  | mem i j => intro s t; simp [SFm.interp]
  | eq i j => intro s t; simp [SFm.interp]
  | bot => intro s t; simp [SFm.interp]
  | imp p q hp hq => intro s t; simp [SFm.interp, hp, hq]
  | all p hp => intro s t; simp [SFm.interp, hp]
end InfArith
