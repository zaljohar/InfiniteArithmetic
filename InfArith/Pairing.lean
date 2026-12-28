import InfArith.Arith

/-! # Iteration, closed limits and pairing -/
namespace InfArith
universe u
variable {O K : Type u} [LinearOrder O] {S : Str O K} [M : BaseModel S]
local infixl:65 " ⊞ " => Str.add S
local infixl:70 " ⊠ " => Str.mul S

section iter
variable (S) (G : O → O) (c : O)

/-- the code `ω·x + n` -/
noncomputable def code (x n : O) : O := (om S ⊠ x) ⊞ n
variable {S} in
theorem code_inj {x n x' n' : O} (hn : n < om S) (hn' : n' < om S)
    (h : code S x n = code S x' n') : x = x' ∧ n = n' := div_unique hn hn' h
theorem DfnRule.InfArith.code {f g : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) (hg : DfO S g) :
    DfO S (fun s t => code S (f s t) (g s t)) := by unfold _root_.InfArith.code; dfn

/-- `F` records the first `n` steps of the iteration of `G` from `c`. -/
def Run (F : K) (n : O) : Prop :=
  S.mem (code S c (zer S)) F ∧
  (∀ m, m ≤ n → ∃ z, S.mem (code S z m) F ∧ ∀ z', S.mem (code S z' m) F → z' = z) ∧
  ∀ m z, m < n → S.mem (code S z m) F → S.mem (code S (G z) (sc S m)) F
/-- `x` is the `n`-th iterate. -/
def It (x n : O) : Prop := ∃ F, Run S G c F n ∧ S.mem (code S x n) F

variable {S G c} (hG : DfO S (fun s _ => G (s 0))) (inc : ∀ x, x < G x)
include hG

theorem run_unique {F F' : K} {n n' : O} (h : Run S G c F n) (h' : Run S G c F' n')
    (m : O) (hm : m < om S) : ∀ z z', m ≤ n → m ≤ n' → S.mem (code S z m) F →
      S.mem (code S z' m) F' → z = z' := by
  refine indω S (P := fun m => ∀ z z', m ≤ n → m ≤ n' → S.mem (code S z m) F →
      S.mem (code S z' m) F' → z = z') (by dfn) ?_ ?_ m hm
  · intro z z' h1 h2 hz hz'
    obtain ⟨w, _, hw⟩ := h.2.1 _ h1
    obtain ⟨w', _, hw'⟩ := h'.2.1 _ h2
    rw [hw z hz, hw' z' hz', ← hw c h.1, ← hw' c h'.1]
  · intro x _ ih z z' h1 h2 hz hz'
    have h1' := sc_le_iff.1 h1; have h2' := sc_le_iff.1 h2
    obtain ⟨w, hw, hw1⟩ := h.2.1 _ h1
    obtain ⟨w', hw', hw1'⟩ := h'.2.1 _ h2
    obtain ⟨u, hu, _⟩ := h.2.1 _ h1'.le
    obtain ⟨u', hu', _⟩ := h'.2.1 _ h2'.le
    have e := ih u u' h1'.le h2'.le hu hu'
    rw [hw1 z hz, hw1' z' hz', ← hw1 _ (h.2.2 _ _ h1' hu), ← hw1' _ (h'.2.2 _ _ h2' hu'), e]

theorem run_exists (n : O) (hn : n < om S) : ∃ F, Run S G c F n := by
  have hD : Dfn S (fun s _ => ∃ F, Run S G c F (s 0)) := by unfold Run; dfn
  refine indω S (P := fun n => ∃ F, Run S G c F n) hD ?_ ?_ n hn
  · obtain ⟨F, hF⟩ := comp S (P := fun p => p = code S c (zer S)) (by dfn)
    refine ⟨F, (hF _).2 rfl, fun m hm => ?_, fun m z hm => absurd hm (not_lt_zer m)⟩
    obtain rfl : m = zer S := le_antisymm hm (zer_le S m)
    exact ⟨c, (hF _).2 rfl, fun z' h => (code_inj (zer_lt_om S) (zer_lt_om S) ((hF _).1 h)).1⟩
  · rintro x hx ⟨F, h⟩
    obtain ⟨z, hz, hz'⟩ := h.2.1 x le_rfl
    obtain ⟨X, hX⟩ := comp S (P := fun p => (S.mem p F ∧ ∃ z m, m ≤ x ∧ p = code S z m) ∨
      p = code S (G z) (sc S x)) (by dfn)
    have hsx := sc_lt_om S hx
    have low : ∀ w m, m ≤ x → (S.mem (code S w m) X ↔ S.mem (code S w m) F) := by
      intro w m hm
      rw [hX]
      refine ⟨fun h => ?_, fun h => .inl ⟨h, w, m, hm, rfl⟩⟩
      rcases h with h | h
      · exact h.1
      · have := (code_inj (lt_of_le_of_lt hm hx) hsx h).2
        exact absurd (this ▸ hm) (not_le.2 (lt_sc S x))
    refine ⟨X, (low _ _ (zer_le S x)).2 h.1, fun m hm => ?_, fun m w hm hw => ?_⟩
    · rcases hm.lt_or_eq with hm | rfl
      · have hm := lt_sc_iff.1 hm
        obtain ⟨w, hw, hw'⟩ := h.2.1 m hm
        exact ⟨w, (low _ _ hm).2 hw, fun z' h' => hw' _ ((low _ _ hm).1 h')⟩
      · refine ⟨G z, (hX _).2 (.inr rfl), fun z' h' => ?_⟩
        rcases (hX _).1 h' with ⟨_, w, m, hm, e⟩ | e
        · have := (code_inj hsx (lt_of_le_of_lt hm hx) e).2
          exact absurd (this ▸ hm) (not_le.2 (lt_sc S x))
        · exact (code_inj hsx hsx e).1
    · have hm := lt_sc_iff.1 hm
      have hw := (low _ _ hm).1 hw
      rcases hm.lt_or_eq with hm | rfl
      · exact (low _ _ (sc_le hm)).2 (h.2.2 _ _ hm hw)
      · rw [hz' w hw]; exact (hX _).2 (.inr rfl)

theorem it_ex {n : O} (hn : n < om S) : ∃ x, It S G c x n := by
  obtain ⟨F, h⟩ := run_exists (c := c) hG n hn
  obtain ⟨z, hz, _⟩ := h.2.1 n le_rfl
  exact ⟨z, F, h, hz⟩
theorem it_unique {n x y : O} (hn : n < om S) : It S G c x n → It S G c y n → x = y :=
  fun ⟨_, h, hx⟩ ⟨_, h', hy⟩ => run_unique hG h h' n hn x y le_rfl le_rfl hx hy
theorem it_sc {n x : O} (hn : n < om S) (hx : It S G c x n) : It S G c (G x) (sc S n) := by
  obtain ⟨F, h, hF⟩ := hx
  obtain ⟨F', h'⟩ := run_exists (c := c) hG _ (sc_lt_om S hn)
  obtain ⟨z, hz, _⟩ := h'.2.1 n (lt_sc S n).le
  have : x = z := run_unique hG h h' n hn _ _ le_rfl (lt_sc S n).le hF hz
  exact ⟨F', h', this ▸ h'.2.2 _ _ (lt_sc S n) hz⟩
include inc
theorem it_mono {n m x y : O} (hm : m < om S) (h : n < m) (hx : It S G c x n)
    (hy : It S G c y m) : x < y := by
  have hD : Dfn S (fun s _ => ∀ n x y, n < s 0 → It S G c x n → It S G c y (s 0) → x < y) := by
    unfold It Run; dfn
  refine indω S (P := fun m => ∀ n x y, n < m → It S G c x n → It S G c y m → x < y) hD
    ?_ ?_ m hm n x y h hx hy
  · intro n _ _ h; exact absurd h (not_lt_zer n)
  · intro m hm ih n x y hn hx hy
    obtain ⟨z, hz⟩ := it_ex (c := c) hG hm
    rw [it_unique hG (sc_lt_om S hm) hy (it_sc hG hm hz)]
    rcases (lt_sc_iff.1 hn).lt_or_eq with h | rfl
    · exact (ih n x z h hx hz).trans (inc z)
    · rw [it_unique hG hm hx hz]; exact inc z

/-- **Iteration Lemma.** There is a bounded class containing `c` and closed under `G`. -/
theorem iteration : ∃ N : K, (∃ k, ∀ x, S.mem x N → x < k) ∧ S.mem c N ∧
    ∀ x, S.mem x N → S.mem (G x) N := by
  have hD : Dfn S (fun s _ => ∃ n, n < om S ∧ It S G c (s 0) n) := by unfold It Run; dfn
  have hD' : Dfn S (fun s _ => s 1 < om S ∧ It S G c (s 0) (s 1)) := by unfold It Run; dfn
  obtain ⟨N, hN⟩ := comp S (P := fun x => ∃ n, n < om S ∧ It S G c x n) hD
  obtain ⟨F, hF⟩ := run_exists (c := c) hG _ (zer_lt_om S)
  refine ⟨N, ?_, (hN _).2 ⟨_, zer_lt_om S, F, hF, hF.1⟩, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := repl S (φ := fun x n => n < om S ∧ It S G c x n)
      (ψ := fun x => ∃ n, n < om S ∧ It S G c x n) hD' hD (om S)
      (fun x ⟨n, hn, h⟩ => ⟨n, hn, hn, h⟩) (by
        rintro a b d e ⟨hb, h⟩ ⟨he, h'⟩
        refine ⟨fun hh => ?_, fun hh => ?_⟩
        · subst hh
          rcases lt_trichotomy b e with l | l | l
          · exact absurd (it_mono hG inc he l h h') (lt_irrefl _)
          · exact l
          · exact absurd (it_mono hG inc hb l h' h) (lt_irrefl _)
        · subst hh; exact it_unique hG hb h h')
    exact ⟨k, fun x hx => hk x ((hN x).1 hx)⟩
  · obtain ⟨n, hn, h⟩ := (hN x).1 hx
    exact (hN _).2 ⟨_, sc_lt_om S hn, it_sc hG hn h⟩
end iter

/-! ### Pairing -/
include M
theorem suits_iff {l a b : O} : S.Suits l a b ↔
    S.IsLim l ∧ a < l ∧ b < l ∧ ∀ x y, x < l → y < l → x ⊠ y < l := by
  simp only [Str.Suits, M.lt_iff]
theorem lub {N : K} (h : ∃ k, ∀ x, S.mem x N → x < k) :
    ∃ l, (∀ x, S.mem x N → x < l) ∧ ∀ k, (∀ x, S.mem x N → x < k) → l ≤ k :=
  least S (P := fun k => ∀ x, S.mem x N → x < k) (by dfn) h
theorem ex_suits (a b : O) : ∃ l, S.Suits l a b := by
  obtain ⟨N, hb, hc, hG⟩ := iteration (S := S) (G := fun x => sc S (x ⊠ x)) (c := a ⊞ b)
    (by dfn) (fun x => lt_sc_iff.2 (by
      rcases (zer_le S x).lt_or_eq with h | rfl
      · exact le_mul_left h x
      · exact zer_le S _))
  obtain ⟨l, hl, hl'⟩ := lub hb
  have up : ∀ r, r < l → ∃ x, S.mem x N ∧ r ≤ x := by
    intro r hr
    by_contra h
    push Not at h
    exact absurd (hl' r h) (not_le.2 hr)
  refine ⟨l, suits_iff.2 ⟨isLim_iff.2 ⟨lt_of_le_of_lt (zer_le S _) (hl _ hc), fun r hr => ?_⟩,
    lt_of_le_of_lt (le_add_right a b) (hl _ hc), lt_of_le_of_lt (le_add_left a b) (hl _ hc),
    fun x y hx hy => ?_⟩⟩
  · obtain ⟨x, hx, hrx⟩ := up r hr
    refine lt_of_le_of_lt ?_ (hl _ (hG x hx))
    refine sc_le (lt_sc_iff.2 (hrx.trans ?_))
    rcases (zer_le S x).lt_or_eq with h | rfl
    · exact le_mul_left h x
    · exact zer_le S _
  · obtain ⟨u, hu, hxu⟩ := up x hx
    obtain ⟨w, hw, hyw⟩ := up y hy
    rcases le_total u w with h | h
    · exact lt_of_le_of_lt (mul_mono (hxu.trans h) hyw) ((lt_sc S _).trans (hl _ (hG w hw)))
    · exact lt_of_le_of_lt (mul_mono hxu (hyw.trans h)) ((lt_sc S _).trans (hl _ (hG u hu)))
theorem ex_pair (a b : O) : ∃ p, S.IsPair p a b := by
  obtain ⟨l, hl, hm⟩ := least S (P := fun l => S.Suits l a b)
    ((Dfn.ofFm (F.suits (.var 0) (.var 1) (.var 2)) |> fun h =>
      Dfn.app3 (R := S.Suits) (h.congr fun s t => by simp) (DfO.var 0) (DfO.const a) (DfO.const b)))
    (ex_suits a b)
  exact ⟨_, l, hl, fun m h => by rw [M.lt_iff, not_lt]; exact hm m h, rfl⟩
theorem pair_unique {p q a b : O} (h : S.IsPair p a b) (h' : S.IsPair q a b) : p = q := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  obtain ⟨m, h3, h4, rfl⟩ := h'
  simp only [M.lt_iff, not_lt] at h2 h4
  rw [le_antisymm (h2 m h3) (h4 l h1)]
variable (S) in
/-- the pair `⟨a,b⟩` -/
noncomputable def pr (a b : O) : O := (ex_pair (S := S) a b).choose
theorem isPair_iff {p a b : O} : S.IsPair p a b ↔ p = pr S a b :=
  ⟨fun h => pair_unique h (ex_pair a b).choose_spec, fun h => h ▸ (ex_pair a b).choose_spec⟩
theorem DfnRule.InfArith.pr {f g : (ℕ → O) → (ℕ → K) → O} (hf : DfO S f) (hg : DfO S g) :
    DfO S (fun s t => pr S (f s t) (g s t)) :=
  DfO.app2 (F := _root_.InfArith.pr S) (((Dfn.ofFm (F.isPair (.var 0) (.var 1) (.var 2)))).congr
    fun s t => by simp [isPair_iff]) hf hg

theorem suits_pos {l a b : O} (h : S.Suits l a b) : zer S < l :=
  (isLim_iff.1 (suits_iff.1 h).1).1
theorem pair_ub {l a b : O} (h : S.Suits l a b) :
    ((l ⊠ l) ⊠ b) ⊞ (l ⊠ a) < (l ⊠ l) ⊠ l := by
  have h0 := suits_pos h
  obtain ⟨hl, ha, hb, _⟩ := suits_iff.1 h
  refine lt_of_lt_of_le (add_lt _ (mul_lt h0 ha)) ?_
  rw [← mul_sc]
  exact mul_le (sc_le hb)
theorem pr_ub {l a b : O} (h : S.Suits l a b) : pr S a b < (l ⊠ l) ⊠ l := by
  obtain ⟨m, h1, h2, e⟩ := isPair_iff.2 (rfl : pr S a b = _)
  simp only [M.lt_iff, not_lt] at h2
  rw [e]
  have := h2 l h
  exact lt_of_lt_of_le (pair_ub h1) (mul_mono (mul_mono this this) this)
/-- **Pairing is one-to-one.** -/
theorem pr_inj {a b a' b' : O} (h : pr S a b = pr S a' b') : a = a' ∧ b = b' := by
  obtain ⟨l, h1, h2, e⟩ := isPair_iff.2 (rfl : pr S a b = _)
  obtain ⟨l', h1', h2', e'⟩ := isPair_iff.2 (rfl : pr S a' b' = _)
  simp only [M.lt_iff, not_lt] at h2 h2'
  have key : ∀ {l a b l' a' b' : O}, S.Suits l a b → S.Suits l' a' b' →
      (∀ m, S.Suits m a' b' → l' ≤ m) → l < l' →
      ((l ⊠ l) ⊠ b) ⊞ (l ⊠ a) < ((l' ⊠ l') ⊠ b') ⊞ (l' ⊠ a') := by
    intro l a b l' a' b' h h' hm hl
    have h0 := suits_pos h; have h0' := suits_pos h'
    obtain ⟨hlim, ha, hb, hc⟩ := suits_iff.1 h
    obtain ⟨_, _, _, hc'⟩ := suits_iff.1 h'
    refine ((pair_ub h).trans (hc' _ _ (hc' _ _ hl hl) hl)).trans_le ?_
    by_cases ha' : a' < l
    · have hb' : ¬ b' < l := fun hb' =>
        absurd (hm l (suits_iff.2 ⟨hlim, ha', hb', hc⟩)) (not_le.2 hl)
      have hb0 : zer S < b' := lt_of_lt_of_le h0 (not_lt.1 hb')
      exact ((le_mul_left h0' l').trans (le_mul_right _ hb0)).trans (le_add_right _ _)
    · have ha0 : zer S < a' := lt_of_lt_of_le h0 (not_lt.1 ha')
      exact (le_mul_right _ ha0).trans (le_add_left _ _)
  rcases lt_trichotomy l l' with hl | rfl | hl
  · exact absurd (e ▸ e' ▸ h) (key h1 h1' h2' hl).ne
  · have h0 := suits_pos h1
    have hh : ((l ⊠ l) ⊠ b) ⊞ (l ⊠ a) = ((l ⊠ l) ⊠ b') ⊞ (l ⊠ a') := by rw [← e, ← e', h]
    obtain ⟨r1, r2⟩ := div_unique (mul_lt h0 (suits_iff.1 h1).2.1)
      (mul_lt h0 (suits_iff.1 h1').2.1) hh
    exact ⟨mul_cancel h0 r2, r1⟩
  · exact absurd (e ▸ e' ▸ h) (key h1' h1 h2 hl).ne'
end InfArith
