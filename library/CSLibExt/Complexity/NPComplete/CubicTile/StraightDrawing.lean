/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.CubicCycle
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A straight drawing from the two pages

Cut the spanning cycle in the final six and rotate only the drawing.
The two extreme positions belong to upper chords. Use signed chord
lengths as ordinates, raising the two extreme positions to a common
height above every other point. A same-page chord strictly inside
another has strictly smaller span.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile.Drawing

variable {m n N i j k l a b : ℕ} {p q : Bool} {bits : List Bool}

/-- Cyclic shift by three, taking the last three vertices to the first
three positions when `N ≥ 3`. -/
def turn (N i : ℕ) := if i + 3 < N then i + 3 else i + 3 - N

/-- The shift stays in the vertex range when there are at least three positions. -/
theorem turn_lt (hn : 3 ≤ N) (hi : i < N) : turn N i < N := by
  unfold turn
  split <;> omega

/-- Positions before the shift can be recovered uniquely on the range. -/
theorem turn_inj (hi : i < N) (hj : j < N) (he : turn N i = turn N j) : i = j := by
  unfold turn at he
  split_ifs at he <;> omega

/-- For at least three vertices, consecutive cyclic pairs in the vertex range stay
consecutive under the shift. -/
theorem turn_consecutive (hn : 3 ≤ N) (hi : i < N) (hj : j < N) (h : Consecutive N i j) :
    Consecutive N (turn N i) (turn N j) := by
  unfold Consecutive at *
  unfold turn
  split_ifs <;> omega

/-- A matching chord with both endpoints given by their shifted positions. -/
def Arc (m n : ℕ) (bits : List Bool) (p : Bool) (i j : ℕ) : Prop :=
  ∃ a b, Chord m n bits p a b ∧ turn (order m n) a = i ∧ turn (order m n) b = j

/-- Every chord can be read from either of its shifted ends. -/
theorem Arc.symm (h : Arc m n bits p i j) : Arc m n bits p j i := by
  obtain ⟨a, b, he, rfl, rfl⟩ := h
  exact ⟨b, a, he.symm, rfl, rfl⟩

/-- For a shift on at least three vertices each shifted chord has two distinct
positions in range. -/
theorem Arc.bounds (h : Arc m n bits p i j) (hn : 3 ≤ order m n) :
    i < order m n ∧ j < order m n ∧ i ≠ j := by
  obtain ⟨a, b, he, rfl, rfl⟩ := h
  obtain ⟨ha, hb, hd⟩ := he.bounds
  exact ⟨turn_lt hn ha, turn_lt hn hb, fun h => hd (turn_inj ha hb h)⟩

/-- The page and partner at a shifted endpoint are unique. -/
theorem Arc.unique (h : Arc m n bits p i j) (h' : Arc m n bits q i k) : p = q ∧ j = k := by
  obtain ⟨a, b, he, rfl, rfl⟩ := h
  obtain ⟨c, d, hf, hh, rfl⟩ := h'
  obtain rfl := turn_inj hf.bounds.1 he.bounds.1 hh
  obtain ⟨rfl, rfl⟩ := he.unique hf
  exact ⟨rfl, rfl⟩

/-- Every shifted position is covered by a chord for a grid with at least
three vertices. -/
theorem arc_exists (bits : List Bool) (hn : 3 ≤ order m n) (hi : i < order m n) :
    ∃ p j, Arc m n bits p i j := by
  let a := if i < 3 then order m n + i - 3 else i - 3
  have ha : a < order m n := by unfold a; split <;> omega
  have he : turn (order m n) a = i := by unfold turn a; split_ifs <;> omega
  obtain ⟨p, b, hb⟩ := chord_exists bits ha
  exact ⟨p, _, a, b, hb, he, rfl⟩

/-- For at least six vertices, a shifted chord with its first endpoint at either extreme
uses the upper page. -/
theorem Arc.extreme (h : Arc m n bits p i j) (hn : 6 ≤ order m n)
    (hi : i = 0 ∨ i + 1 = order m n) : p = true := by
  obtain ⟨hl, hr⟩ := chord_cut bits (show 0 < order m n by omega)
  rcases hi with hi | hi
  · exact (h.unique ⟨_, _, hr, by unfold turn; split <;> omega, rfl⟩).1
  · exact (h.unique ⟨_, _, hl.symm, by unfold turn; split <;> omega, rfl⟩).1

private theorem rotate_four {c d : ℕ} (ha : a < N) (hb : b < N)
    (hc : c < N) (hd : d < N) (h₁ : turn N a < turn N b) (h₂ : turn N b < turn N c)
    (h₃ : turn N c < turn N d) :
    (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
    (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
  unfold turn at *
  split_ifs at * <;> omega

/-- Shifting preserves nonalternation of same-page chords. -/
theorem Arc.nested (h : Arc m n bits p i j) (h' : Arc m n bits p k l)
    (hl : i < k) (hm : k < j) : l ≤ j := by
  by_contra! hr
  obtain ⟨a, b, he, rfl, rfl⟩ := h
  obtain ⟨c, d, hf, rfl, rfl⟩ := h'
  obtain ⟨ha, hb, _⟩ := he.bounds
  obtain ⟨hc, hd, _⟩ := hf.bounds
  rcases rotate_four ha hc hb hd hl hm hr with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ |
    ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact h₃.not_ge (he.nested hf (h₁.trans h₂) (h₂.trans h₃) h₁ h₂)
  · exact h₃.not_ge (hf.nested he.symm (h₁.trans h₂) (h₂.trans h₃) h₁ h₂)
  · exact h₃.not_ge (he.symm.nested hf.symm (h₁.trans h₂) (h₂.trans h₃) h₁ h₂)
  · exact h₃.not_ge (hf.symm.nested he (h₁.trans h₂) (h₂.trans h₃) h₁ h₂)

/-- The partner of a strictly intermediate position on the same page is
itself strictly intermediate. -/
theorem Arc.inner (h : Arc m n bits p i j) (h' : Arc m n bits p k l)
    (hl : i < k) (hm : k < j) : i < l ∧ l < j := by
  have ht := h.nested h' hl hm
  have h₁ : l ≠ i := by
    rintro rfl
    exact hm.ne (h'.symm.unique h).2
  have h₂ : l ≠ j := by
    rintro rfl
    exact hl.ne (h.symm.unique h'.symm).2
  rcases lt_or_gt_of_ne h₁ with hh | hh
  · exact (hm.not_ge (h'.symm.nested h hh hl)).elim
  · exact ⟨hh, lt_of_le_of_ne ht h₂⟩

/-- Both endpoints of a matching chord get its signed span, except that the
extreme positions are raised to the total vertex count. -/
def Heights (m n : ℕ) (bits : List Bool) (y : ℕ → ℤ) : Prop :=
  ∀ p i j, Arc m n bits p i j →
    y i = if i = 0 ∨ i + 1 = order m n then (order m n : ℤ)
      else if p then ((max i j - min i j : ℕ) : ℤ) else -((max i j - min i j : ℕ) : ℤ)

private theorem exists_heights (m n : ℕ) (bits : List Bool) :
    ∃ y, Heights m n bits y := by
  classical
  let y (i : ℕ) := if i = 0 ∨ i + 1 = order m n then (order m n : ℤ)
    else if h : ∃ p j, Arc m n bits p i j then
      let j := h.choose_spec.choose
      if h.choose then ((max i j - min i j : ℕ) : ℤ) else -((max i j - min i j : ℕ) : ℤ)
    else 0
  refine ⟨y, fun p i j he => ?_⟩
  have h : ∃ p j, Arc m n bits p i j := ⟨p, j, he⟩
  obtain ⟨hp, hj⟩ := h.choose_spec.choose_spec.unique he
  simp only [y, dite_eq_left h]
  rw [hj, hp]

variable {y : ℕ → ℤ}

/-- The two endpoints of any shifted upper chord have positive height and
the two endpoints of any shifted lower chord have negative height when
the grid has at least six vertices. -/
theorem Heights.sign (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Arc m n bits p i j) :
    if p then 0 < y i ∧ 0 < y j else y i < 0 ∧ y j < 0 := by
  have := he.bounds (by omega)
  rw [h p i j he, h p j i he.symm]
  cases p
  · have h₁ : ¬(i = 0 ∨ i + 1 = order m n) := fun t => Bool.false_ne_true (he.extreme hn t)
    have h₂ : ¬(j = 0 ∨ j + 1 = order m n) := fun t => Bool.false_ne_true (he.symm.extreme hn t)
    simp only [Bool.false_eq_true, ite_false, ite_eq_right h₁, ite_eq_right h₂]
    omega
  · simp only [ite_true]
    split_ifs <;> omega

/-- The endpoints of a long edge lie strictly above all intermediate
vertices or strictly below them. -/
def Separates (y : ℕ → ℤ) (i j : ℕ) : Prop :=
  (∀ k, i < k → k < j → y k < y i ∧ y k < y j) ∨
  (∀ k, i < k → k < j → y i < y k ∧ y j < y k)

private theorem arc_separates (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Arc m n bits p i j) : Separates y i j := by
  have hj := (he.bounds (by omega)).2.1
  cases p
  · right
    intro k hl hm
    obtain ⟨q, l, hf⟩ := arc_exists bits (show 3 ≤ order m n by omega) (hm.trans hj)
    cases q
    · have := he.inner hf hl hm
      rw [h _ _ _ he, h _ _ _ he.symm, h _ _ _ hf]
      have h₁ : ¬(i = 0 ∨ i + 1 = order m n) := fun t => Bool.false_ne_true (he.extreme hn t)
      have h₂ : ¬(j = 0 ∨ j + 1 = order m n) := fun t => Bool.false_ne_true (he.symm.extreme hn t)
      have hk : ¬(k = 0 ∨ k + 1 = order m n) := by omega
      simp only [Bool.false_eq_true, ite_false, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right hk]
      omega
    · have h₀ : y i < 0 ∧ y j < 0 := h.sign hn he
      have h₁ : 0 < y k ∧ 0 < y l := h.sign hn hf
      omega
  · left
    intro k hl hm
    obtain ⟨q, l, hf⟩ := arc_exists bits (show 3 ≤ order m n by omega) (hm.trans hj)
    cases q
    · have h₀ : 0 < y i ∧ 0 < y j := h.sign hn he
      have h₁ : y k < 0 ∧ y l < 0 := h.sign hn hf
      omega
    · have := he.inner hf hl hm
      rw [h _ _ _ he, h _ _ _ he.symm, h _ _ _ hf]
      simp only [ite_true]
      split_ifs <;> omega

private theorem closing_separates (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (hi : i = 0) (hj : j + 1 = order m n) : Separates y i j := by
  obtain ⟨_, _, h₁⟩ := arc_exists bits (show 3 ≤ order m n by omega) (show i < order m n by omega)
  obtain ⟨_, _, h₂⟩ := arc_exists bits (show 3 ≤ order m n by omega) (show j < order m n by omega)
  left
  intro k hl hm
  obtain ⟨p, l, he⟩ := arc_exists bits (show 3 ≤ order m n by omega) (show k < order m n by omega)
  have := he.bounds (by omega)
  rw [h _ _ _ h₁, h _ _ _ h₂, h _ _ _ he]
  split_ifs <;> omega

/-- Either a cycle step or a chord, in shifted positions. -/
def Edge (m n : ℕ) (bits : List Bool) (i j : ℕ) : Prop :=
  Consecutive (order m n) i j ∨ ∃ p, Arc m n bits p i j

private theorem separates (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Edge m n bits i j) (hij : i < j) : Separates y i j := by
  rcases he with hcy | ⟨p, ha⟩
  · rcases hcy with h₁ | h₁ | ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact .inl fun k hl hm => by omega
    · omega
    · exact closing_separates h hn hi hj
    · omega
  · exact arc_separates h hn ha

open SimpleGraph
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung
  (ori' ori'_swap segment_comm segment_sep segment_share)

private noncomputable def point (y : ℕ → ℤ) (i : ℕ) : ℝ × ℝ := (i, y i)

private theorem under (hl : i < k) (hm : k < j) (h : y k < y i ∧ y k < y j) :
    ori' (point y i) (point y j) (point y k) < 0 := by
  have hx₁ : (i : ℝ) < k := Nat.cast_lt.mpr hl
  have hx₂ : (k : ℝ) < j := Nat.cast_lt.mpr hm
  have hy₁ : (y k : ℝ) < y i := Int.cast_lt.mpr h.1
  have hy₂ : (y k : ℝ) < y j := Int.cast_lt.mpr h.2
  unfold ori' point
  dsimp
  linarith only [mul_pos (sub_pos.mpr hx₁) (sub_pos.mpr hy₂),
    mul_pos (sub_pos.mpr hx₂) (sub_pos.mpr hy₁)]

private theorem above (hl : i < k) (hm : k < j) (h : y i < y k ∧ y j < y k) :
    0 < ori' (point y i) (point y j) (point y k) := by
  have hx₁ : (i : ℝ) < k := Nat.cast_lt.mpr hl
  have hx₂ : (k : ℝ) < j := Nat.cast_lt.mpr hm
  have hy₁ : (y i : ℝ) < y k := Int.cast_lt.mpr h.1
  have hy₂ : (y j : ℝ) < y k := Int.cast_lt.mpr h.2
  unfold ori' point
  dsimp
  linarith only [mul_pos (sub_pos.mpr hx₁) (sub_pos.mpr hy₂),
    mul_pos (sub_pos.mpr hx₂) (sub_pos.mpr hy₁)]

private theorem off_line (h : Separates y i j) (hl : i < k) (hm : k < j) :
    ori' (point y i) (point y j) (point y k) ≠ 0 := by
  rcases h with h | h
  · exact (under hl hm (h k hl hm)).ne
  · exact (above hl hm (h k hl hm)).ne'

private def Meet (y : ℕ → ℤ) (i j k l : ℕ) : Prop :=
  Segment (point y i) (point y j) ∩ Segment (point y k) (point y l) ⊆
    ({point y i, point y j} : Set (ℝ × ℝ)) ∩ {point y k, point y l}

private theorem Meet.symm (h : Meet y i j k l) : Meet y k l i j :=
  fun _ ha => (h ha.symm).symm

private theorem meet_nested (h : Separates y i j) (hk : i ≤ k) (hl : l ≤ j) (hkl : k < l)
    (hne : i ≠ k ∨ j ≠ l) : Meet y i j k l := by
  intro w hw
  rcases hk.eq_or_lt with rfl | hik
  · have hlj := lt_of_le_of_ne hl (Ne.symm (hne.resolve_left (not_not.mpr rfl)))
    have he : w = point y i := segment_share _ _ _ (off_line h hkl hlj) hw
    simp [he]
  rcases hl.eq_or_lt with rfl | hlj
  · have hn : ori' (point y l) (point y i) (point y k) ≠ 0 := by
      rw [ori'_swap]
      exact neg_ne_zero.mpr (off_line h hik hkl)
    rw [segment_comm (point y i), segment_comm (point y k)] at hw
    have he : w = point y l := segment_share _ _ _ hn hw
    simp [he]
  have hkj := hkl.trans hlj
  have hil := hik.trans hkl
  exfalso
  apply segment_sep _ _ _ _ _ hw
  rcases h with h | h
  · exact mul_pos_of_neg_of_neg (under hik hkj (h k hik hkj)) (under hil hlj (h l hil hlj))
  · exact mul_pos (above hik hkj (h k hik hkj)) (above hil hlj (h l hil hlj))

private theorem meet_left (hij : i < j) (hkl : k < l) (hle : j ≤ k) : Meet y i j k l := by
  rintro w ⟨⟨t, ht, ht', hx, hy⟩, ⟨u, hu, hu', hx', hy'⟩⟩
  have hi : (i : ℝ) < j := Nat.cast_lt.mpr hij
  have hk : (k : ℝ) < l := Nat.cast_lt.mpr hkl
  have hj : (j : ℝ) ≤ k := Nat.cast_le.mpr hle
  simp only [point] at hx hy hx' hy' ⊢
  have hg := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hi.le)
  have hf := mul_nonneg hu (sub_nonneg.mpr hk.le)
  have ht₁ : t = 1 := by
    by_contra h
    linarith only [hx, hx', hj, hf, mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' h)) (sub_pos.mpr hi)]
  have hu₀ : u = 0 := by
    by_contra h
    linarith only [hx, hx', hj, hg, mul_pos (lt_of_le_of_ne hu (Ne.symm h)) (sub_pos.mpr hk)]
  subst t u
  have hw₁ : w = ((j : ℝ), (y j : ℝ)) := by ext <;> simp [hx, hy]
  have hw₂ : w = ((k : ℝ), (y k : ℝ)) := by ext <;> simp [hx', hy']
  exact ⟨Or.inr hw₁, Or.inl hw₂⟩

private theorem segment_side (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Arc m n bits p i j) {w : ℝ × ℝ} (hw : w ∈ Segment (point y i) (point y j)) :
    if p then 0 < w.2 else w.2 < 0 := by
  obtain ⟨t, ht, ht', _, hy⟩ := hw
  simp only [point] at hy
  have hsign := h.sign hn he
  cases p
  · change y i < 0 ∧ y j < 0 at hsign
    have hi : (y i : ℝ) < 0 := by exact_mod_cast hsign.1
    have hj : (y j : ℝ) < 0 := by exact_mod_cast hsign.2
    change w.2 < 0
    rcases ht'.eq_or_lt with rfl | hlt
    · simpa [hy] using hj
    · linarith only [hy, mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hi,
        mul_nonpos_of_nonneg_of_nonpos ht hj.le]
  · change 0 < y i ∧ 0 < y j at hsign
    have hi : 0 < (y i : ℝ) := by exact_mod_cast hsign.1
    have hj : 0 < (y j : ℝ) := by exact_mod_cast hsign.2
    change 0 < w.2
    rcases ht'.eq_or_lt with rfl | hlt
    · simpa [hy] using hj
    · linarith only [hy, mul_pos (sub_pos.mpr hlt) hi, mul_nonneg ht hj.le]

private theorem meet_alternate (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Edge m n bits i j) (hf : Edge m n bits k l) (hl : i < k) (hm : k < j)
    (hr : j < l) (hb : l < order m n) : Meet y i j k l := by
  rcases he with hc | ⟨p, he⟩
  · unfold Consecutive at hc
    omega
  rcases hf with hc | ⟨q, hf⟩
  · unfold Consecutive at hc
    omega
  have hp : p ≠ q := by
    rintro rfl
    exact hr.not_ge (he.nested hf hl hm)
  intro w hw
  have h₁ := segment_side h hn he hw.1
  have h₂ := segment_side h hn hf hw.2
  cases p <;> cases q <;> first | contradiction | exact (lt_asymm h₁ h₂).elim

private theorem meet_increasing (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Edge m n bits i j) (hf : Edge m n bits k l)
    (hij : i < j) (hkl : k < l) (hj : j < order m n) (hl : l < order m n)
    (hne : i ≠ k ∨ j ≠ l) : Meet y i j k l := by
  have ho : j ≤ k ∨ l ≤ i ∨ (i ≤ k ∧ l ≤ j) ∨ (k ≤ i ∧ j ≤ l) ∨
      (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j) := by omega
  rcases ho with h₁ | h₁ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact meet_left hij hkl h₁
  · exact (meet_left hkl hij h₁).symm
  · exact meet_nested (separates h hn he hij) ha hb hkl hne
  · exact (meet_nested (separates h hn hf hkl) ha hb hij (by omega)).symm
  · exact meet_alternate h hn he hf ha hb hc hl
  · exact (meet_alternate h hn hf he ha hb hc hj).symm

private theorem shift_edge (hn : 6 ≤ order m n) (hi : i < order m n) (hj : j < order m n)
    (he : Adj m n bits i j) :
    Edge m n bits (turn (order m n) i) (turn (order m n) j) := by
  rcases he with hc | ⟨p, h⟩
  · exact .inl (turn_consecutive (by omega) hi hj hc)
  · exact .inr ⟨p, i, j, h, rfl, rfl⟩

private theorem meet_edges (h : Heights m n bits y) (hn : 6 ≤ order m n)
    (he : Edge m n bits i j) (he' : Edge m n bits j i)
    (hf : Edge m n bits k l) (hf' : Edge m n bits l k)
    (hi : i < order m n) (hj : j < order m n) (hk : k < order m n) (hl : l < order m n)
    (hij : i ≠ j) (hkl : k ≠ l) (hne : i ≠ k ∨ j ≠ l) (hne' : i ≠ l ∨ j ≠ k) :
    Meet y i j k l := by
  have swap {a b c d : ℕ} (hh : Meet y b a c d) : Meet y a b c d := by
    unfold Meet
    rw [segment_comm, Set.pair_comm]
    exact hh
  rcases lt_or_gt_of_ne hij with h₁ | h₁ <;> rcases lt_or_gt_of_ne hkl with h₂ | h₂
  · exact meet_increasing h hn he hf h₁ h₂ hj hl hne
  · exact (swap (meet_increasing h hn he hf' h₁ h₂ hj hk hne').symm).symm
  · exact swap (meet_increasing h hn he' hf h₁ h₂ hi hl hne'.symm)
  · exact swap (swap (meet_increasing h hn he' hf' h₁ h₂ hi hk hne.symm).symm).symm

/-- For a grid with at least six vertices, any simple graph on the numbered
vertices whose edges are cycle steps or matching chords has a straight-line
planar drawing. Segment separation and the shared-endpoint cases use
`Jung.segment_sep` and `Jung.segment_share`. -/
theorem planar (bits : List Bool) (hn : 6 ≤ order m n)
    (G : SimpleGraph (Fin (order m n))) (he : ∀ i j, G.Adj i j → Adj m n bits i.val j.val) :
    G.IsPlanar := by
  obtain ⟨y, hy⟩ := exists_heights m n bits
  let x := fun i : Fin (order m n) => turn (order m n) i.val
  have hx : Function.Injective x := fun i j h => Fin.ext (turn_inj i.isLt j.isLt h)
  have hb (i) : x i < order m n := turn_lt (by omega) i.isLt
  have hf : Function.Injective (fun i => point y (x i)) := by
    intro i j hij
    exact hx (Nat.cast_injective (R := ℝ) (congrArg Prod.fst hij))
  have hj (i j) (h : G.Adj i j) : Edge m n bits (x i) (x j) :=
    shift_edge hn i.isLt j.isLt (he i j h)
  right
  refine ⟨_, hf, fun _ _ h => hf.ne h.ne, ?_⟩
  intro i j k l hij hkl hn'
  refine meet_edges hy hn (hj i j hij) (hj j i hij.symm) (hj k l hkl) (hj l k hkl.symm)
    (hb i) (hb j) (hb k) (hb l) (hx.ne hij.ne) (hx.ne hkl.ne) ?_ ?_
  · by_contra! hu
    exact hn' (by rw [hx hu.1, hx hu.2])
  · by_contra! hu
    exact hn' (by rw [hx hu.1, hx hu.2, Set.pair_comm])

end MetaMathlibExt.Complexity.NPComplete.CubicTile.Drawing
