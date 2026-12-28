import InfArith.Definitions
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WellFounded

/-!
# Numbering the bounded sets of ordinals

`posn` lists the bounded sets of ordinals in order of length; among sets of the
same finite length it follows the binary order.
-/
namespace InfArith.Position
open Ordinal Set

/-- the least strict upper bound -/
noncomputable def len (s : Set Ord) : Ord := sInf {k | ∀ y ∈ s, y < k}

/-- `n` has the elements of `s` as its binary digits -/
def Digits (n : ℕ) (s : Set Ord) : Prop := ∀ j : ℕ, n.testBit j = true ↔ (j : Ord) ∈ s
open Classical in
noncomputable def bin (s : Set Ord) : ℕ := if h : ∃ n, Digits n s then h.choose else 0
/-- some injection, to break the remaining ties -/
noncomputable def tie : Set Ord → Ordinal.{1} := typein (WellOrderingRel (α := Set Ord))
theorem tie_inj : Function.Injective tie := typein_injective _

abbrev Key := Ord ×ₗ (ℕ ×ₗ Ordinal.{1})
noncomputable def key (s : Set Ord) : Key := toLex (len s, toLex (bin s, tie s))
theorem key_inj : Function.Injective key := by
  intro s t h
  have := congrArg (fun k : Key => (ofLex (ofLex k).2).2) h
  exact tie_inj this

/-- a bounded set of ordinals, to be ordered by `key` -/
@[ext] structure N where
  val : Set Ord
  property : BddAbove val
noncomputable instance : LinearOrder N := LinearOrder.lift' (fun s => key s.1)
  (fun _ _ h => N.ext (key_inj h))
theorem lt_def {s t : N} : s < t ↔ key s.1 < key t.1 := Iff.rfl
instance : WellFoundedLT N := ⟨(InvImage.wf (fun s : N => key s.1) wellFounded_lt).apply⟩

theorem len_spec (s : N) : ∀ y ∈ s.1, y < len s.1 := by
  obtain ⟨k, hk⟩ := s.2
  exact csInf_mem (s := {k | ∀ y ∈ s.1, y < k}) ⟨Order.succ k, fun y hy => Order.lt_succ_of_le (hk hy)⟩
theorem len_le_of_lt {s t : N} (h : s < t) : len s.1 ≤ len t.1 := by
  rcases (Prod.Lex.toLex_lt_toLex.1 (lt_def.1 h)) with h | h
  · exact h.le
  · exact h.1.le

instance small_below (n : N) : Small.{0} {m // m < n} := by
  let f : {m // m < n} → Set (Iio (len n.1)) := fun m => {x | x.1 ∈ m.1.1}
  refine small_of_injective (f := f) fun a b h => Subtype.ext (N.ext (Set.ext fun y => ?_))
  constructor
  · intro hy
    have hl := (len_spec a.1 y hy).trans_le (len_le_of_lt a.2)
    exact (Set.ext_iff.1 h ⟨y, hl⟩).1 hy
  · intro hy
    have hl := (len_spec b.1 y hy).trans_le (len_le_of_lt b.2)
    exact (Set.ext_iff.1 h ⟨y, hl⟩).2 hy
theorem not_small : ¬ Small.{0} N := fun _ => by
  have : Small.{0} Ord := small_of_injective (β := N) (f := fun o => ⟨{o}, bddAbove_singleton⟩)
    fun a b h => Set.singleton_injective (congrArg N.val h)
  exact not_small_ordinal.{0,0} this

noncomputable def pos : N → Ord :=
  wellFounded_lt.fix (r := ((· < ·) : N → N → Prop)) fun n ih => ⨆ m : {m // m < n}, Order.succ (ih m.1 m.2)
theorem pos_eq (n : N) : pos n = ⨆ m : {m // m < n}, Order.succ (pos m.1) :=
  WellFounded.fix_eq _ _ n
theorem pos_strictMono : StrictMono pos := by
  intro m n h
  rw [pos_eq n]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun m : {m // m < n} => Order.succ (pos m.1)) ⟨m, h⟩)
theorem pos_surj : Function.Surjective pos := by
  intro o
  have ex : ∃ n, o ≤ pos n := by
    by_contra h
    push Not at h
    exact not_small (small_of_injective (β := Iio o) (f := fun n => ⟨pos n, h n⟩)
      fun a b h => pos_strictMono.injective (congrArg (Subtype.val (p := (· ∈ Iio o))) h))
  obtain ⟨n, hn, hm⟩ := wellFounded_lt.has_min {n | o ≤ pos n} ex
  refine ⟨n, le_antisymm ?_ hn⟩
  rw [pos_eq]
  exact Ordinal.iSup_le fun m => Order.succ_le_of_lt (not_le.1 fun h => hm m.1 h m.2)

theorem ex_digits (s : Set Ord) (n : ℕ) (h : ∀ y ∈ s, y < n) : ∃ k, Digits k s := by
  classical
  refine ⟨Nat.ofBits (fun i : Fin n => decide (((i : ℕ) : Ord) ∈ s)), fun j => ?_⟩
  by_cases hj : j < n
  · simp [Nat.testBit_ofBits_lt _ _ hj]
  · rw [Nat.testBit_ofBits_ge _ _ (not_lt.1 hj)]
    simp only [Bool.false_eq_true, false_iff]
    exact fun hs => hj (by exact_mod_cast h _ hs)
theorem bin_spec {s : Set Ord} {n : ℕ} (h : ∀ y ∈ s, y < n) : Digits (bin s) s := by
  have := ex_digits s n h
  rw [bin, dite_eq_left this]; exact this.choose_spec

open Classical in
/-- the position of a bounded set (and `0` for unbounded ones) -/
noncomputable def posn (s : Set Ord) : Ord := if h : BddAbove s then pos ⟨s, h⟩ else 0
theorem posn_inj {s t : Set Ord} (hs : BddAbove s) (ht : BddAbove t) (h : posn s = posn t) : s = t := by
  rw [posn, posn, dite_eq_left hs, dite_eq_left ht] at h
  exact congrArg N.val (pos_strictMono.injective h)
theorem posn_surj (o : Ord) : ∃ s, BddAbove s ∧ posn s = o := by
  obtain ⟨⟨s, hs⟩, h⟩ := pos_surj o
  exact ⟨s, hs, by rw [posn, dite_eq_left hs, h]⟩
theorem posn_len {s t : Set Ord} (hs : BddAbove s) (ht : BddAbove t) (h : len s < len t) :
    posn s < posn t := by
  rw [posn, posn, dite_eq_left hs, dite_eq_left ht]
  exact pos_strictMono (lt_def.2 <| Prod.Lex.toLex_lt_toLex.2 (.inl h))
theorem posn_bin {s t : Set Ord} {n : ℕ} (hs : ∀ y ∈ s, y < n) (ht : ∀ y ∈ t, y < n)
    (h : len s = len t) (j : Ord) (hjs : j ∉ s) (hjt : j ∈ t)
    (hh : ∀ k, j < k → (k ∈ s ↔ k ∈ t)) : posn s < posn t := by
  have bs : BddAbove s := ⟨n, fun y hy => (hs y hy).le⟩
  have bt : BddAbove t := ⟨n, fun y hy => (ht y hy).le⟩
  rw [posn, posn, dite_eq_left bs, dite_eq_left bt]
  refine pos_strictMono (lt_def.2 <| Prod.Lex.toLex_lt_toLex.2 (.inr ⟨h, Prod.Lex.toLex_lt_toLex.2 (.inl ?_)⟩))
  have ds := bin_spec hs
  have dt := bin_spec ht
  obtain ⟨i, rfl⟩ := lt_omega0.1 ((ht j hjt).trans (natCast_lt_omega0 n))
  refine Nat.lt_of_testBit i ?_ ((dt i).2 hjt) fun k hk => ?_
  · exact Bool.eq_false_iff.2 fun h => hjs ((ds i).1 h)
  · rw [Bool.eq_iff_iff, ds, dt]
    exact hh k (by exact_mod_cast hk)
end InfArith.Position
