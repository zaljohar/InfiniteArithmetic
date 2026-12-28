import InfArith.Pairing

/-! # Numerals and the sets they code -/
namespace InfArith
universe u
section
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : BaseModel S]
include M

theorem bit0_iff {X : K} {y : O} : S.Bit0 X y ↔ S.mem (pr S y (zer S)) X := by
  simp only [Str.Bit0, isZero_zer, isPair_iff]
  exact ⟨fun ⟨_, _, rfl, rfl, h⟩ => h, fun h => ⟨_, _, rfl, rfl, h⟩⟩
theorem bit1_iff {X : K} {y : O} : S.Bit1 X y ↔ S.mem (pr S y (sc S (zer S))) X := by
  simp only [Str.Bit1, isZero_zer, isPair_iff, isSucc_sc]
  exact ⟨fun ⟨_, _, _, rfl, rfl, rfl, h⟩ => h, fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩
theorem zer_ne_one : zer S ≠ sc S (zer S) := (lt_sc S _).ne

variable (S) in
/-- `l` is the least strict upper bound of `P`. -/
def IsLen (P : O → Prop) (l : O) : Prop := (∀ y, P y → y < l) ∧ ∀ k, (∀ y, P y → y < k) → l ≤ k
omit M in
theorem IsLen.unique {P : O → Prop} {l m : O} (h : IsLen P l) (h' : IsLen P m) : l = m :=
  le_antisymm (h.2 m h'.1) (h'.2 l h.1)
theorem ex_len {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) (hb : ∃ k, ∀ y, P y → y < k) :
    ∃ l, IsLen P l := least S (P := fun k => ∀ y, P y → y < k) (by dfn) hb

theorem isNum_iff {X : K} {l : O} : S.IsNum X l ↔
    (∀ p, S.mem p X → ∃ y, y < l ∧ (p = pr S y (zer S) ∨ p = pr S y (sc S (zer S)))) ∧
    (∀ y, y < l → ((S.Bit0 X y ∨ S.Bit1 X y) ∧ ¬ (S.Bit0 X y ∧ S.Bit1 X y))) ∧
    IsLen (S.Bit1 X) l := by
  simp only [Str.IsNum, IsLen, M.lt_iff, not_lt, isZero_zer, isSucc_sc, isPair_iff]
  refine and_congr (forall₂_congr fun p _ => ?_) Iff.rfl
  exact ⟨fun ⟨y, _, _, h, rfl, rfl, h'⟩ => ⟨y, h, h'⟩, fun ⟨y, h, h'⟩ => ⟨y, _, _, h, rfl, rfl, h'⟩⟩

/-- numerals with the same `1`-positions are equal -/
theorem num_ext {X Y : K} {l m : O} (hX : S.IsNum X l) (hY : S.IsNum Y m)
    (h : ∀ y, S.Bit1 X y ↔ S.Bit1 Y y) : X = Y := by
  obtain ⟨x1, x2, x3⟩ := isNum_iff.1 hX
  obtain ⟨y1, y2, y3⟩ := isNum_iff.1 hY
  have e : l = m := x3.unique (by rw [show S.Bit1 X = S.Bit1 Y from funext fun y => propext (h y)]; exact y3)
  subst e
  have key : ∀ {X Y : K}, (∀ p, S.mem p X → ∃ y, y < l ∧ (p = pr S y (zer S) ∨ p = pr S y (sc S (zer S)))) →
      (∀ y, y < l → ((S.Bit0 X y ∨ S.Bit1 X y) ∧ ¬ (S.Bit0 X y ∧ S.Bit1 X y))) →
      (∀ y, y < l → ((S.Bit0 Y y ∨ S.Bit1 Y y) ∧ ¬ (S.Bit0 Y y ∧ S.Bit1 Y y))) →
      (∀ y, S.Bit1 X y ↔ S.Bit1 Y y) → ∀ p, S.mem p X → S.mem p Y := by
    intro X Y h1 h2 h2' h p hp
    obtain ⟨y, hy, rfl | rfl⟩ := h1 p hp
    · have b0 := bit0_iff.2 hp
      rcases (h2' y hy).1 with c | c
      · exact bit0_iff.1 c
      · exact absurd ⟨b0, (h y).2 c⟩ (h2 y hy).2
    · exact bit1_iff.1 ((h y).1 (bit1_iff.2 hp))
  exact cext S fun p => ⟨key x1 x2 y2 h p, key y1 y2 x2 (fun y => (h y).symm) p⟩

/-- every definable bounded collection is the class of `1`-positions of a numeral -/
theorem num_ex {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) {l : O} (hl : IsLen P l) :
    ∃ X, S.IsNum X l ∧ ∀ y, S.Bit1 X y ↔ P y := by
  obtain ⟨X, hX⟩ := comp S (P := fun p => ∃ y, y < l ∧
    ((P y ∧ p = pr S y (sc S (zer S))) ∨ (¬ P y ∧ p = pr S y (zer S)))) (by dfn)
  have b1 : ∀ y, S.Bit1 X y ↔ P y := by
    intro y
    rw [bit1_iff, hX]
    constructor
    · rintro ⟨w, _, ⟨h, e⟩ | ⟨_, e⟩⟩
      · exact (pr_inj e).1 ▸ h
      · exact absurd (pr_inj e).2.symm zer_ne_one
    · exact fun h => ⟨y, hl.1 y h, .inl ⟨h, rfl⟩⟩
  have b0 : ∀ y, S.Bit0 X y ↔ y < l ∧ ¬ P y := by
    intro y
    rw [bit0_iff, hX]
    constructor
    · rintro ⟨w, hw, ⟨_, e⟩ | ⟨h, e⟩⟩
      · exact absurd (pr_inj e).2 zer_ne_one
      · obtain rfl := (pr_inj e).1; exact ⟨hw, h⟩
    · exact fun h => ⟨y, h.1, .inr ⟨h.2, rfl⟩⟩
  refine ⟨X, isNum_iff.2 ⟨fun p hp => ?_, fun y hy => ?_, ?_⟩, b1⟩
  · obtain ⟨y, hy, ⟨_, h⟩ | ⟨_, h⟩⟩ := (hX p).1 hp
    · exact ⟨y, hy, .inr h⟩
    · exact ⟨y, hy, .inl h⟩
  · rw [b0, b1]; tauto
  · rwa [show S.Bit1 X = P from funext fun y => propext (b1 y)]

end
section
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : CoreModel S]
include M
theorem ax_uniq {X Y : K} {l m : O} (hX : S.IsNum X l) (hY : S.IsNum Y m)
    (h : S.val X = S.val Y) : X = Y := by
  have := M.core _ .uniqueness (fun _ => l) (fun _ => X)
  simp only [Ax.uniqueness, sat_allC, sat_allO, sat_imp, sat_isNum, sat_eq, sat_ceq, tm_var,
    tm_val, scons_zero, scons_one] at this
  exact this X Y l m hX hY h
theorem ax_total (x : O) : ∃ X l, S.IsNum X l ∧ S.val X = x := by
  have := M.neK
  have := M.core _ .totality (fun _ => x) (fun _ => Classical.arbitrary K)
  simp only [Ax.totality, sat_allO, sat_exC, sat_exO, sat_and, sat_isNum, sat_eq, tm_var,
    tm_val, scons_zero, scons_one] at this
  exact this x
theorem ax_val3 {X Y : K} {l m : O} (hX : S.IsNum X l) (hY : S.IsNum Y m) (h : l < m) :
    S.val X < S.val Y := by
  have := M.core _ .valuation3 (fun _ => l) (fun _ => X)
  simp only [Ax.valuation3, sat_allC, sat_allO, sat_imp, sat_isNum, sat_lt, tm_var,
    tm_val, scons_zero, scons_one, M.lt_iff] at this
  exact this X Y l m hX hY h

theorem E_val {X : K} {l : O} (hX : S.IsNum X l) (y : O) : S.E y (S.val X) ↔ S.Bit1 X y :=
  ⟨fun ⟨_, _, hY, e, h⟩ => ax_uniq hY hX e ▸ h, fun h => ⟨X, l, hX, rfl, h⟩⟩
theorem len_E {X : K} {l : O} (hX : S.IsNum X l) : IsLen (fun y => S.E y (S.val X)) l := by
  simp only [E_val hX]; exact (isNum_iff.1 hX).2.2
/-- **Set existence** -/
theorem set_ex {P : O → Prop} (hP : Dfn S (fun s _ => P (s 0))) (hb : ∃ k, ∀ y, P y → y < k) :
    ∃ x, ∀ y, S.E y x ↔ P y := by
  obtain ⟨l, hl⟩ := ex_len hP hb
  obtain ⟨X, hX, h⟩ := num_ex hP hl
  exact ⟨S.val X, fun y => (E_val hX y).trans (h y)⟩
/-- **Extensionality** -/
theorem E_ext {x y : O} (h : ∀ z, S.E z x ↔ S.E z y) : x = y := by
  obtain ⟨X, l, hX, rfl⟩ := ax_total (S := S) x
  obtain ⟨Y, m, hY, rfl⟩ := ax_total (S := S) y
  rw [num_ext hX hY fun z => by rw [← E_val hX, ← E_val hY, h]]
theorem ex_lenE (x : O) : ∃ l, IsLen (fun y => S.E y x) l := by
  obtain ⟨X, l, hX, rfl⟩ := ax_total (S := S) x
  exact ⟨l, len_E hX⟩
/-- a shorter set is smaller -/
theorem lt_of_len {x y l m : O} (hx : IsLen (fun z => S.E z x) l) (hy : IsLen (fun z => S.E z y) m)
    (h : l < m) : x < y := by
  obtain ⟨X, l', hX, rfl⟩ := ax_total (S := S) x
  obtain ⟨Y, m', hY, rfl⟩ := ax_total (S := S) y
  obtain rfl := hx.unique (len_E hX)
  obtain rfl := hy.unique (len_E hY)
  exact ax_val3 hX hY h
omit M in
theorem isLen_Iio (l : O) : IsLen (fun y => y < l) l :=
  ⟨fun _ h => h, fun _ h => not_lt.1 fun h' => absurd (h _ h') (lt_irrefl _)⟩
omit M in
theorem isLen_of {x l : O} (h : ∀ y, S.E y x ↔ y < l) : IsLen (fun y => S.E y x) l := by
  simp only [h]; exact isLen_Iio l
theorem ones_ge (l : O) : ∀ o, (∀ y, S.E y o ↔ y < l) → l ≤ o := by
  refine ind S (P := fun l => ∀ o, (∀ y, S.E y o ↔ y < l) → l ≤ o) (by dfn) (fun l ih o ho => ?_) l
  refine not_lt.1 fun h => ?_
  obtain ⟨o', ho'⟩ := set_ex (S := S) (P := fun y => y < o) (by dfn) ⟨o, fun _ h => h⟩
  have h1 := ih o h o' ho'
  have h2 : o' < o := lt_of_len (isLen_of ho') (isLen_of ho) h
  exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
/-- **Valuation 2**, derived: elements of `x` are below `x`. -/
theorem E_lt {y x : O} (h : S.E y x) : y < x := by
  obtain ⟨l, hl⟩ := ex_lenE (S := S) x
  obtain ⟨o, ho⟩ := set_ex (S := S) (P := fun z => z < y) (by dfn) ⟨y, fun _ h => h⟩
  exact lt_of_le_of_lt (ones_ge y o ho)
    (lt_of_len (isLen_of ho) hl (hl.1 y h))
/-- subsets are bounded -/
theorem sub_bdd (x : O) : ∃ k, ∀ y, (∀ z, S.E z y → S.E z x) → y < k := by
  obtain ⟨l, hl⟩ := ex_lenE (S := S) x
  obtain ⟨k, hk⟩ := set_ex (S := S) (P := fun z => z < sc S l) (by dfn) ⟨_, fun _ h => h⟩
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨m, hm⟩ := ex_lenE (S := S) y
  exact lt_of_len hm (isLen_of hk)
    (lt_sc_iff.2 (hm.2 l fun z hz => hl.1 z (hy z hz)))
end
end InfArith
