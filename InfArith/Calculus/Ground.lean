import InfArith.Definitions
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Closed formulas are evaluated syntactically at tuples of terms in a supply
of parameters. Atomic equations and relations have separate ground nodes. -/
namespace Ground
open FirstOrder Language

variable {L : Language.{0,0}} {n k : ℕ}

end Ground
