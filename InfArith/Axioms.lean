import InfArith.Definitions
import InfArith.Syntax

/-!
# The axioms of infinite arithmetic

Each defined notion occurs twice: as a formula (`F.…`) and as a property of an
interpretation (`Str.…`). The simp lemmas identify them.
-/
namespace InfArith
universe u
variable {O K : Type u} (S : Str O K)

namespace Str
end Str

/-! ## The same notions as formulas -/
namespace F
open Fm
local notation "o" => Tm.var

end F

section
variable {S} {s : ℕ → O} {t : ℕ → K}
@[simp] theorem sat_isZero (z) : S.sat s t (F.isZero z) ↔ S.IsZero (S.tm s t z) := by
  simp [F.isZero, Str.IsZero]
@[simp] theorem sat_isSucc (x y) :
    S.sat s t (F.isSucc x y) ↔ S.IsSucc (S.tm s t x) (S.tm s t y) := by
  simp [F.isSucc, Str.IsSucc]
@[simp] theorem sat_isLim (l) : S.sat s t (F.isLim l) ↔ S.IsLim (S.tm s t l) := by
  simp [F.isLim, Str.IsLim]
@[simp] theorem sat_suits (l a b) :
    S.sat s t (F.suits l a b) ↔ S.Suits (S.tm s t l) (S.tm s t a) (S.tm s t b) := by
  simp [F.suits, Str.Suits]
@[simp] theorem sat_isPair (p a b) :
    S.sat s t (F.isPair p a b) ↔ S.IsPair (S.tm s t p) (S.tm s t a) (S.tm s t b) := by
  simp [F.isPair, Str.IsPair]
@[simp] theorem sat_bit0 (X y) : S.sat s t (F.bit0 X y) ↔ S.Bit0 (t X) (S.tm s t y) := by
  simp [F.bit0, Str.Bit0]
@[simp] theorem scons_two {α : Type u} (x : α) (s : ℕ → α) : scons x s 2 = s 1 := rfl
@[simp] theorem scons_three {α : Type u} (x : α) (s : ℕ → α) : scons x s 3 = s 2 := rfl
@[simp] theorem scons_four {α : Type u} (x : α) (s : ℕ → α) : scons x s 4 = s 3 := rfl
@[simp] theorem scons_five {α : Type u} (x : α) (s : ℕ → α) : scons x s 5 = s 4 := rfl
@[simp] theorem sat_bit1 (X y) : S.sat s t (F.bit1 X y) ↔ S.Bit1 (t X) (S.tm s t y) := by
  simp [F.bit1, Str.Bit1]
@[simp] theorem sat_isNum (X l) : S.sat s t (F.isNum X l) ↔ S.IsNum (t X) (S.tm s t l) := by
  simp [F.isNum, Str.IsNum]
@[simp] theorem sat_e (y x) : S.sat s t (F.e y x) ↔ S.E (s y) (s x) := by
  simp [F.e, Str.E]
@[simp] theorem sat_inj (G x y) :
    S.sat s t (F.inj G x y) ↔ S.Inj (t G) (S.tm s t x) (S.tm s t y) := by
  simp [F.inj, Str.Inj]
@[simp] theorem sat_isCard (x) : S.sat s t (F.isCard x) ↔ S.IsCard (S.tm s t x) := by
  simp [F.isCard, Str.IsCard]
end

/-! ## Axioms -/
namespace Ax
open Fm
local notation "o" => Tm.var

/- Order -/
/- Arithmetic -/
/- Classes -/
/- Values -/
end Ax

end InfArith
