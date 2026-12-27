/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Weak rectangle visibility recognition belongs to NP

A certificate gives a pair of endpoint rectangles and a band for each listed edge.
Rank compression preserves all comparisons among their coordinates. The verifier checks
the side attachments, consistency and disjointness of endpoint rectangles, and that
bands avoid all rectangle interiors. Isolated vertices can be placed outside the layout.
A coloring certificate with one available color per vertex checks graph well-formedness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev WeakRectangleVisibilityInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : WeakRectangleVisibilityInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : WeakRectangleVisibilityInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- An axis-parallel rectangle, by its coordinates `(x₁, x₂, y₁, y₂)`. -/
abbrev Rect := ℝ × ℝ × ℝ × ℝ

/-- The closed region `[x₁, x₂] × [y₁, y₂]` of a rectangle. -/
def Rect.region (r : Rect) : Set (ℝ × ℝ) :=
  Set.Icc r.1 r.2.1 ×ˢ Set.Icc r.2.2.1 r.2.2.2

/-- The interior of a rectangle `(x₁, x₂, y₁, y₂)` with real coordinates: the open region
`(x₁, x₂) × (y₁, y₂)` of `ℝ × ℝ`. -/
def Rect.interiorRegion (r : Rect) : Set (ℝ × ℝ) :=
  Set.Ioo r.1 r.2.1 ×ˢ Set.Ioo r.2.2.1 r.2.2.2

/-- A rectangle is non-degenerate: `x₁ < x₂` and `y₁ < y₂`. -/
def Rect.NonDegenerate (r : Rect) : Prop :=
  r.1 < r.2.1 ∧ r.2.2.1 < r.2.2.2

/-- The four sides of a rectangle: `0` left `{x₁} × [y₁, y₂]`, `1` right `{x₂} × [y₁, y₂]`,
`2` bottom `[x₁, x₂] × {y₁}`, `3` top `[x₁, x₂] × {y₂}`. -/
def Rect.side (r : Rect) : Fin 4 → Set (ℝ × ℝ) :=
  ![{r.1} ×ˢ Set.Icc r.2.2.1 r.2.2.2, {r.2.1} ×ˢ Set.Icc r.2.2.1 r.2.2.2,
    Set.Icc r.1 r.2.1 ×ˢ {r.2.2.1}, Set.Icc r.1 r.2.1 ×ˢ {r.2.2.2}]

/-- The side opposite side `k`: left and right, bottom and top. -/
def oppositeSide : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- `R` is a rectangle layout: every vertex gets a non-degenerate rectangle, and the closed
rectangles of distinct vertices are disjoint. -/
def IsRectangleLayout {V : Type*} (R : V → Rect) : Prop :=
  (∀ v, (R v).NonDegenerate) ∧ ∀ u v, u ≠ v → Disjoint (R u).region (R v).region

/-- `B` is a band of visibility between the rectangles of `u` and `v` in the layout `R`: a closed
non-degenerate rectangle such that one side of `B` is contained in a side of `R u`, the opposite
side of `B` is contained in a side of `R v`, and `B` does not intersect the interior of any
rectangle of the layout. -/
def IsBandOfVisibility {V : Type*} (R : V → Rect) (u v : V) (B : Rect) : Prop :=
  B.NonDegenerate ∧
    (∃ k, (∃ j, B.side k ⊆ (R u).side j) ∧ ∃ j, B.side (oppositeSide k) ⊆ (R v).side j) ∧
    ∀ w, Disjoint B.region (R w).interiorRegion

/-- `G` is a weak rectangle visibility graph: some rectangle layout of its vertices has a band of
visibility between the rectangles of the two ends of every edge. -/
def IsWeakRectangleVisibilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ R : V → Rect, IsRectangleLayout R ∧ ∀ u v, G.Adj u v → ∃ B, IsBandOfVisibility R u v B

/-- The graph of the instance is a weak rectangle visibility graph. -/
def WeakRectangleVisibilityFeasible (i : WeakRectangleVisibilityInstance) : Prop :=
  IsWeakRectangleVisibilityGraph (Graph i)

open Classical in
/-- RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS as a decision problem over bitstrings. -/
noncomputable def weakRectangleVisibilityRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := WeakRectangleVisibilityInstance) x with
  | some i => decide (WellFormed i ∧ WeakRectangleVisibilityFeasible i)
  | none => false

private abbrev Box (α : Type) := α × α × α × α

private abbrev Valid {α : Type} [LT α] (a : Box α) : Prop :=
  a.1 < a.2.1 ∧ a.2.2.1 < a.2.2.2

private abbrev Separated {α : Type} [LT α] (a b : Box α) : Prop :=
  a.2.1 < b.1 ∨ b.2.1 < a.1 ∨ a.2.2.2 < b.2.2.1 ∨ b.2.2.2 < a.2.2.1

private abbrev Avoids {α : Type} [LE α] (a b : Box α) : Prop :=
  a.2.1 ≤ b.1 ∨ b.2.1 ≤ a.1 ∨ a.2.2.2 ≤ b.2.2.1 ∨ b.2.2.2 ≤ a.2.2.1

private abbrev Vertical {α : Type} [LE α] (x : α) (a b : Box α) : Prop :=
  (x = b.1 ∨ x = b.2.1) ∧ b.2.2.1 ≤ a.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2

private abbrev Horizontal {α : Type} [LE α] (y : α) (a b : Box α) : Prop :=
  (y = b.2.2.1 ∨ y = b.2.2.2) ∧ b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1

private abbrev Attaches {α : Type} [LE α] (a b c : Box α) : Prop :=
  (Vertical c.1 c a ∧ Vertical c.2.1 c b) ∨
  (Vertical c.2.1 c a ∧ Vertical c.1 c b) ∨
  (Horizontal c.2.2.1 c a ∧ Horizontal c.2.2.2 c b) ∨
  (Horizontal c.2.2.2 c a ∧ Horizontal c.2.2.1 c b)

private theorem disjoint_closed {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Disjoint (Set.Icc a b) (Set.Icc c d) ↔ b < c ∨ d < a := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra! hn
    exact h (a := max a c) ⟨le_max_left _ _, max_le hab hn.1⟩
      ⟨le_max_right _ _, max_le hn.2 hcd⟩
  · rintro (h | h) x ⟨hax, hxb⟩ ⟨hcx, hxd⟩
    · exact h.not_ge (hcx.trans hxb)
    · exact h.not_ge (hax.trans hxd)

private theorem disjoint_open {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Disjoint (Set.Icc a b) (Set.Ioo c d) ↔ b ≤ c ∨ d ≤ a := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra! hn
    have hh : max a c < min b d :=
      lt_min (max_lt hab hn.1) (max_lt hn.2 hcd)
    obtain ⟨x, hl, hu⟩ := exists_between hh
    exact h (a := x) ⟨((le_max_left _ _).trans_lt hl).le, (hu.trans_le (min_le_left _ _)).le⟩
      ⟨(le_max_right _ _).trans_lt hl, hu.trans_le (min_le_right _ _)⟩
  · rintro (h | h) x ⟨hax, hxb⟩ ⟨hcx, hxd⟩
    · exact (hcx.trans_le (hxb.trans h)).false
    · exact (hxd.trans_le (h.trans hax)).false

private theorem separated_iff {a b : Rect} (ha : Valid a) (hb : Valid b) :
    Separated a b ↔ Disjoint a.region b.region := by
  simp only [Rect.region, Set.disjoint_prod, disjoint_closed ha.1.le hb.1.le,
    disjoint_closed ha.2.le hb.2.le, or_assoc]

private theorem avoids_iff {a b : Rect} (ha : Valid a) (hb : Valid b) :
    Avoids a b ↔ Disjoint a.region b.interiorRegion := by
  simp only [Rect.region, Rect.interiorRegion, Set.disjoint_prod, disjoint_open ha.1 hb.1,
    disjoint_open ha.2 hb.2, or_assoc]

private theorem interval_not_subset_singleton {l h p : ℝ} (hl : l < h) :
    ¬ (Set.Icc l h ⊆ {p}) := by
  intro hs
  have h₁ : l = p := hs ⟨le_rfl, hl.le⟩
  have h₂ : h = p := hs ⟨hl.le, le_rfl⟩
  exact hl.ne (h₁.trans h₂.symm)

private theorem exists_side (P : Fin 4 → Prop) :
    (∃ j, P j) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr hj))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private theorem side_zero (a : Rect) :
    a.side 0 = {a.1} ×ˢ Set.Icc a.2.2.1 a.2.2.2 := rfl

private theorem side_one (a : Rect) :
    a.side 1 = {a.2.1} ×ˢ Set.Icc a.2.2.1 a.2.2.2 := rfl

private theorem side_two (a : Rect) : a.side 2 = Set.Icc a.1 a.2.1 ×ˢ {a.2.2.1} := rfl

private theorem side_three (a : Rect) : a.side 3 = Set.Icc a.1 a.2.1 ×ˢ {a.2.2.2} := rfl

private theorem vertical_iff {b a : Rect} (hb : Valid b) (x : ℝ) :
    Vertical x b a ↔ ∃ j : Fin 4, {x} ×ˢ Set.Icc b.2.2.1 b.2.2.2 ⊆ a.side j := by
  have ne : ({x} ×ˢ Set.Icc b.2.2.1 b.2.2.2 : Set (ℝ × ℝ)).Nonempty :=
    (Set.singleton_nonempty x).prod (Set.nonempty_Icc.mpr hb.2.le)
  rw [exists_side]
  simp only [side_zero, side_one, side_two, side_three, Set.prod_subset_prod_iff' ne,
    Set.singleton_subset_iff, Set.mem_singleton_iff, Set.Icc_subset_Icc_iff hb.2.le,
    interval_not_subset_singleton hb.2, and_false, or_false]
  tauto

private theorem horizontal_iff {b a : Rect} (hb : Valid b) (y : ℝ) :
    Horizontal y b a ↔ ∃ j : Fin 4, Set.Icc b.1 b.2.1 ×ˢ {y} ⊆ a.side j := by
  have ne : (Set.Icc b.1 b.2.1 ×ˢ {y} : Set (ℝ × ℝ)).Nonempty :=
    (Set.nonempty_Icc.mpr hb.1.le).prod (Set.singleton_nonempty y)
  rw [exists_side]
  simp only [side_zero, side_one, side_two, side_three, Set.prod_subset_prod_iff' ne,
    Set.singleton_subset_iff, Set.mem_singleton_iff, Set.Icc_subset_Icc_iff hb.1.le,
    interval_not_subset_singleton hb.1, false_and, false_or]
  tauto

private theorem attaches_iff {a b c : Rect} (hc : Valid c) :
    Attaches a b c ↔ ∃ k, (∃ j, c.side k ⊆ a.side j) ∧
      ∃ j, c.side (oppositeSide k) ⊆ b.side j := by
  rw [exists_side]
  change Attaches a b c ↔
    ((∃ j, {c.1} ×ˢ Set.Icc c.2.2.1 c.2.2.2 ⊆ a.side j) ∧
      (∃ j, {c.2.1} ×ˢ Set.Icc c.2.2.1 c.2.2.2 ⊆ b.side j)) ∨
    ((∃ j, {c.2.1} ×ˢ Set.Icc c.2.2.1 c.2.2.2 ⊆ a.side j) ∧
      (∃ j, {c.1} ×ˢ Set.Icc c.2.2.1 c.2.2.2 ⊆ b.side j)) ∨
    ((∃ j, Set.Icc c.1 c.2.1 ×ˢ {c.2.2.1} ⊆ a.side j) ∧
      (∃ j, Set.Icc c.1 c.2.1 ×ˢ {c.2.2.2} ⊆ b.side j)) ∨
    ((∃ j, Set.Icc c.1 c.2.1 ×ˢ {c.2.2.2} ⊆ a.side j) ∧
      (∃ j, Set.Icc c.1 c.2.1 ×ˢ {c.2.2.1} ⊆ b.side j))
  simp only [← vertical_iff hc, ← horizontal_iff hc]

private abbrev Tagged (α : Type) := ℕ × Box α

private abbrev Row (α : Type) := Tagged α × Tagged α × Box α

private abbrev Covers {α : Type} (e : ℕ × ℕ) (r : Row α) : Prop :=
  r.1.1 = e.1 ∧ r.2.1.1 = e.2

private abbrev ValidRow {α : Type} [LinearOrder α] (r : Row α) : Prop :=
  Valid r.1.2 ∧ Valid r.2.1.2 ∧ Valid r.2.2 ∧ Attaches r.1.2 r.2.1.2 r.2.2

private abbrev Agree {α : Type} [LinearOrder α] (a b : Tagged α) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 ≠ b.1 ∧ Separated a.2 b.2)

private abbrev Compatible {α : Type} [LinearOrder α] (r s : Row α) : Prop :=
  Agree r.1 s.1 ∧ Agree r.1 s.2.1 ∧ Agree r.2.1 s.1 ∧ Agree r.2.1 s.2.1 ∧
  Avoids r.2.2 s.1.2 ∧ Avoids r.2.2 s.2.1.2

private def Certifies (es : List (ℕ × ℕ)) (rs : List (Row ℕ)) : Prop :=
  (∀ e ∈ es, ∃ r ∈ rs, Covers e r) ∧
  (∀ r ∈ rs, ValidRow r) ∧ ∀ r ∈ rs, ∀ s ∈ rs, Compatible r s

private def boxMap {α β : Type} (f : α → β) (b : Box α) : Box β :=
  (f b.1, f b.2.1, f b.2.2.1, f b.2.2.2)

private def realBox (b : Box ℕ) : Rect := boxMap (fun n : ℕ => (n : ℝ)) b

private theorem real_valid {b : Box ℕ} (h : Valid b) : Valid (realBox b) := by
  simpa only [Valid, realBox, boxMap, Nat.cast_lt] using h

private theorem real_separated {a b : Box ℕ} (h : Separated a b) :
    Separated (realBox a) (realBox b) := by
  simpa only [Separated, realBox, boxMap, Nat.cast_lt] using h

private theorem real_avoids {a b : Box ℕ} (h : Avoids a b) : Avoids (realBox a) (realBox b) := by
  simpa only [Avoids, realBox, boxMap, Nat.cast_le] using h

private theorem real_attaches {a b c : Box ℕ} (h : Attaches a b c) :
    Attaches (realBox a) (realBox b) (realBox c) := by
  simpa only [Attaches, Vertical, Horizontal, realBox, boxMap, Nat.cast_le, Nat.cast_inj]
    using h

private def Seen (rs : List (Row ℕ)) (x : ℕ) (a : Box ℕ) : Prop :=
  ∃ r ∈ rs, (x, a) = r.1 ∨ (x, a) = r.2.1

private theorem seen_valid {es : List (ℕ × ℕ)} {rs : List (Row ℕ)} (h : Certifies es rs)
    {x : ℕ} {a : Box ℕ} (ha : Seen rs x a) : Valid a := by
  obtain ⟨r, hr, he | he⟩ := ha
  · simpa only [← he] using (h.2.1 r hr).1
  · simpa only [← he] using (h.2.1 r hr).2.1

private theorem seen_agree {es : List (ℕ × ℕ)} {rs : List (Row ℕ)} (h : Certifies es rs)
    {x y : ℕ} {a b : Box ℕ} (ha : Seen rs x a) (hb : Seen rs y b) :
    Agree ((x, a) : Tagged ℕ) (y, b) := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  have hc := h.2.2 r hr s hs
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rw [ha, hb]
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1

private theorem seen_avoids {es : List (ℕ × ℕ)} {rs : List (Row ℕ)} (h : Certifies es rs)
    {r : Row ℕ} (hr : r ∈ rs) {x : ℕ} {a : Box ℕ} (ha : Seen rs x a) :
    Avoids r.2.2 a := by
  obtain ⟨s, hs, he | he⟩ := ha
  · simpa only [← he] using (h.2.2 r hr s hs).2.2.2.2.1
  · simpa only [← he] using (h.2.2 r hr s hs).2.2.2.2.2

private def isolatedBox (x : ℕ) : Rect :=
  (-(3 * (x : ℝ) + 3), -(3 * (x : ℝ) + 2), 0, 1)

private theorem isolated_valid (x : ℕ) : Valid (isolatedBox x) := by
  constructor <;> dsimp [isolatedBox] <;> linarith

private theorem isolated_left (x : ℕ) (b : Box ℕ) : (isolatedBox x).2.1 < (realBox b).1 := by
  dsimp [isolatedBox, realBox, boxMap]
  have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (b.1 : ℝ) := Nat.cast_nonneg _
  linarith

private theorem isolated_separated {x y : ℕ} (h : x ≠ y) :
    Separated (isolatedBox x) (isolatedBox y) := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · have hh : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hxy
    right; left
    dsimp [isolatedBox]
    linarith
  · have hh : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hyx
    left
    dsimp [isolatedBox]
    linarith

private theorem sound {i : WeakRectangleVisibilityInstance} {rs : List (Row ℕ)}
    (h : Certifies i.2 rs) : WeakRectangleVisibilityFeasible i := by
  classical
  let R (v : Fin i.1) : Rect :=
    if hv : ∃ a, Seen rs v.val a then realBox hv.choose else isolatedBox v.val
  have seen_rect (v : Fin i.1) {a : Box ℕ} (ha : Seen rs v.val a) : R v = realBox a := by
    have hv : ∃ b, Seen rs v.val b := ⟨a, ha⟩
    simp only [R, dite_eq_left hv]
    rcases seen_agree h hv.choose_spec ha with he | hn
    · exact congrArg realBox he.2
    · exact (hn.1 rfl).elim
  have hv (v : Fin i.1) : Valid (R v) := by
    by_cases hs : ∃ a, Seen rs v.val a
    · rw [seen_rect v hs.choose_spec]
      exact real_valid (seen_valid h hs.choose_spec)
    · simp only [R, dite_eq_right hs]
      exact isolated_valid _
  have band (u v : Fin i.1) (he : (u.val, v.val) ∈ i.2) :
      ∃ c : Rect, Valid c ∧ Attaches (R u) (R v) c ∧ ∀ w, Avoids c (R w) := by
    obtain ⟨r, hr, hcov⟩ := h.1 _ he
    have hu : Seen rs u.val r.1.2 :=
      ⟨r, hr, Or.inl (Prod.ext hcov.1.symm rfl)⟩
    have hw : Seen rs v.val r.2.1.2 :=
      ⟨r, hr, Or.inr (Prod.ext hcov.2.symm rfl)⟩
    have hh := h.2.1 r hr
    refine ⟨realBox r.2.2, real_valid hh.2.2.1, ?_, ?_⟩
    · rw [seen_rect u hu, seen_rect v hw]
      exact real_attaches hh.2.2.2
    · intro w
      by_cases hs : ∃ a, Seen rs w.val a
      · rw [seen_rect w hs.choose_spec]
        exact real_avoids (seen_avoids h hr hs.choose_spec)
      · simp only [R, dite_eq_right hs]
        exact Or.inr (Or.inl (isolated_left _ _).le)
  refine ⟨R, ⟨hv, ?_⟩, ?_⟩
  · intro u v huv
    apply (separated_iff (hv u) (hv v)).mp
    have hne : u.val ≠ v.val := fun he => huv (Fin.ext he)
    by_cases hu : ∃ a, Seen rs u.val a <;> by_cases hw : ∃ a, Seen rs v.val a
    · rw [seen_rect u hu.choose_spec, seen_rect v hw.choose_spec]
      rcases seen_agree h hu.choose_spec hw.choose_spec with he | hs
      · exact (hne he.1).elim
      · exact real_separated hs.2
    · rw [seen_rect u hu.choose_spec]
      simp only [R, dite_eq_right hw]
      exact Or.inr (Or.inl (isolated_left _ _))
    · rw [seen_rect v hw.choose_spec]
      simp only [R, dite_eq_right hu]
      exact Or.inl (isolated_left _ _)
    · simp only [R, dite_eq_right hu, dite_eq_right hw]
      exact isolated_separated hne
  · intro u v hadj
    change u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) at hadj
    rcases hadj.2 with he | he
    · obtain ⟨c, hc, ha, hd⟩ := band u v he
      exact ⟨c, hc, (attaches_iff hc).mp ha, fun w => (avoids_iff hc (hv w)).mp (hd w)⟩
    · obtain ⟨c, hc, ha, hd⟩ := band v u he
      have hs : Attaches (R u) (R v) c := by
        rcases ha with h | h | h | h
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        · exact Or.inl ⟨h.2, h.1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
      exact ⟨c, hc, (attaches_iff hc).mp hs, fun w => (avoids_iff hc (hv w)).mp (hd w)⟩

private def boxCoords {α : Type} (b : Box α) : List α :=
  [b.1, b.2.1, b.2.2.1, b.2.2.2]

private def rowCoords {α : Type} (r : Row α) : List α :=
  boxCoords r.1.2 ++ boxCoords r.2.1.2 ++ boxCoords r.2.2

private def mapTagged {α β : Type} (f : α → β) (a : Tagged α) : Tagged β :=
  (a.1, boxMap f a.2)

private def mapRow {α β : Type} (f : α → β) (r : Row α) : Row β :=
  (mapTagged f r.1, mapTagged f r.2.1, boxMap f r.2.2)

private theorem rank_agree (f : ℝ → ℕ) {a b : Tagged ℝ}
    (h : Agree a b) (hs : Separated a.2 b.2 → Separated (boxMap f a.2) (boxMap f b.2)) :
    Agree (mapTagged f a) (mapTagged f b) := by
  rcases h with ⟨he, hb⟩ | ⟨he, hb⟩
  · exact Or.inl ⟨he, congrArg (boxMap f) hb⟩
  · exact Or.inr ⟨he, hs hb⟩

private theorem length_row_coords (rs : List (Row ℝ)) :
    (rs.flatMap rowCoords).length = 12 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, rowCoords, boxCoords,
      List.length_nil, Nat.mul_succ]
    omega

private theorem compress (rs : List (Row ℝ))
    (hv : ∀ r ∈ rs, ValidRow r) (hc : ∀ r ∈ rs, ∀ s ∈ rs, Compatible r s) :
    ∃ f : ℝ → ℕ,
      (∀ r ∈ rs, ValidRow (mapRow f r)) ∧
      (∀ r ∈ rs, ∀ s ∈ rs, Compatible (mapRow f r) (mapRow f s)) ∧
      ∀ r ∈ rs, ∀ x ∈ rowCoords (mapRow f r), x < 12 * rs.length := by
  classical
  let coords := rs.flatMap rowCoords
  let S := coords.toFinset
  let E := S.orderIsoOfFin rfl
  let f (x : ℝ) := if hx : x ∈ S then (E.symm ⟨x, hx⟩).val else 0
  have mem {r : Row ℝ} (hr : r ∈ rs) {x : ℝ} (hx : x ∈ rowCoords r) : x ∈ S :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, hr, hx⟩)
  have lt {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : f x < f y ↔ x < y := by
    simp only [f, dite_eq_left hx, dite_eq_left hy]
    exact E.symm.lt_iff_lt (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
  have le {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : f x ≤ f y ↔ x ≤ y := by
    simpa only [not_lt] using (not_congr (lt hy hx))
  have eq {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : f x = f y ↔ x = y := by
    simp only [le_antisymm_iff, le hx hy, le hy hx]
  have len : coords.length = 12 * rs.length := length_row_coords rs
  refine ⟨f, ?_, ?_, ?_⟩
  · intro r hr
    simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]) only
      [ValidRow, Valid, Attaches, Vertical, Horizontal, mapRow, mapTagged, boxMap, lt, le, eq]
      using hv r hr
  · intro r hr s hs
    have h := hc r hr s hs
    refine ⟨rank_agree f h.1 ?_, rank_agree f h.2.1 ?_, rank_agree f h.2.2.1 ?_,
      rank_agree f h.2.2.2.1 ?_, ?_, ?_⟩
    · intro hd
      simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]
                            | apply mem hs; simp [rowCoords, boxCoords]) only
        [Separated, boxMap, lt] using hd
    · intro hd
      simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]
                            | apply mem hs; simp [rowCoords, boxCoords]) only
        [Separated, boxMap, lt] using hd
    · intro hd
      simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]
                            | apply mem hs; simp [rowCoords, boxCoords]) only
        [Separated, boxMap, lt] using hd
    · intro hd
      simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]
                            | apply mem hs; simp [rowCoords, boxCoords]) only
        [Separated, boxMap, lt] using hd
    · simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]
                            | apply mem hs; simp [rowCoords, boxCoords]) only
        [Avoids, mapRow, mapTagged, boxMap, le] using h.2.2.2.2.1
    · simpa (disch := solve | apply mem hr; simp [rowCoords, boxCoords]
                            | apply mem hs; simp [rowCoords, boxCoords]) only
        [Avoids, mapRow, mapTagged, boxMap, le] using h.2.2.2.2.2
  · intro r hr x hx
    have hm : rowCoords (mapRow f r) = (rowCoords r).map f := by
      simp [rowCoords, boxCoords, mapRow, mapTagged, boxMap]
    rw [hm] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simp only [f, dite_eq_left (mem hr hy)]
    have hCard : S.card ≤ coords.length := List.toFinset_card_le coords
    exact (E.symm ⟨y, mem hr hy⟩).isLt.trans_le (hCard.trans len.le)

private theorem complete {i : WeakRectangleVisibilityInstance}
    (hw : WellFormed i) (hf : WeakRectangleVisibilityFeasible i) :
    ∃ rs : List (Row ℕ), Certifies i.2 rs ∧ rs.length = i.2.length ∧
      ∀ r ∈ rs, r.1.1 < i.1 ∧ r.2.1.1 < i.1 ∧
        ∀ x ∈ rowCoords r, x < 12 * i.2.length := by
  classical
  obtain ⟨R, hR, hband⟩ := hf
  let src (e : {e // e ∈ i.2}) : Fin i.1 := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let dst (e : {e // e ∈ i.2}) : Fin i.1 := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  have adj (e : {e // e ∈ i.2}) : (Graph i).Adj (src e) (dst e) :=
    ⟨fun h => (hw.2 _ e.property).2.2.1 (congrArg Fin.val h), Or.inl e.property⟩
  let band (e : {e // e ∈ i.2}) := (hband (src e) (dst e) (adj e)).choose
  have hb (e : {e // e ∈ i.2}) : IsBandOfVisibility R (src e) (dst e) (band e) :=
    (hband (src e) (dst e) (adj e)).choose_spec
  let tag (u : Fin i.1) : Tagged ℝ := (u.val, R u)
  let row (e : {e // e ∈ i.2}) : Row ℝ := (tag (src e), tag (dst e), band e)
  let rs := i.2.attach.map row
  have hlen : rs.length = i.2.length := by simp [rs]
  have hv : ∀ r ∈ rs, ValidRow r := by
    intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨hR.1 _, hR.1 _, (hb e).1, (attaches_iff (hb e).1).mpr (hb e).2.1⟩
  have agree (u v : Fin i.1) : Agree (tag u) (tag v) := by
    by_cases h : u.val = v.val
    · exact Or.inl ⟨h, congrArg R (Fin.ext h)⟩
    · exact Or.inr ⟨h, (separated_iff (hR.1 u) (hR.1 v)).mpr
        (hR.2 u v fun he => h (congrArg Fin.val he))⟩
  have hc : ∀ r ∈ rs, ∀ s ∈ rs, Compatible r s := by
    intro r hr s hs
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨agree _ _, agree _ _, agree _ _, agree _ _,
      (avoids_iff (hb e).1 (hR.1 _)).mpr ((hb e).2.2 (src g)),
      (avoids_iff (hb e).1 (hR.1 _)).mpr ((hb e).2.2 (dst g))⟩
  obtain ⟨f, hfv, hfc, hbound⟩ := compress rs hv hc
  refine ⟨rs.map (mapRow f), ⟨?_, ?_, ?_⟩, by simpa only [List.length_map] using hlen, ?_⟩
  · intro e he
    let a : {e // e ∈ i.2} := ⟨e, he⟩
    refine ⟨mapRow f (row a), List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_attach _ a)), rfl, rfl⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact hfv q hq
  · intro r hr s hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hfc q hq t ht
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    refine ⟨?_, ?_, fun x hx => (hbound q hq x hx).trans_eq (congrArg (12 * ·) hlen)⟩
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
      exact (src e).isLt
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
      exact (dst e).isLt

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private def readFields {α β : Type} (f : List Bool → α) (g : List Bool → β)
    (p : List Bool) : α × β :=
  (f (firstFrame p), g (afterFrame p))

private def readBox : List Bool → Box ℕ :=
  readFields decodeNat (readFields decodeNat (readFields decodeNat decodeNat))

private def readTagged : List Bool → Tagged ℕ :=
  readFields decodeNat readBox

private def readRow : List Bool → Row ℕ :=
  readFields readTagged (readFields readTagged readBox)

private theorem read_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : List Bool → α} {g : List Bool → β}
    (hf : ∀ {p a}, bitDecode p = some a → f p = a)
    (hg : ∀ {p b}, bitDecode p = some b → g p = b)
    {p : List Bool} {q : α × β} (h : bitDecode p = some q) :
    readFields f g p = q := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (hf ha) (hg hb)

private theorem read_nat {p : List Bool} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n := Option.some.inj h

private theorem read_pair {p : List Bool} {n : ℕ × ℕ} (h : bitDecode p = some n) :
    readFields decodeNat decodeNat p = n := read_prod read_nat read_nat h

private theorem read_box {p : List Bool} {b : Box ℕ} (h : bitDecode p = some b) :
    readBox p = b := read_prod read_nat (read_prod read_nat read_pair) h

private theorem read_tagged {p : List Bool} {a : Tagged ℕ} (h : bitDecode p = some a) :
    readTagged p = a := read_prod read_nat read_box h

private theorem read_row {p : List Bool} {r : Row ℕ} (h : bitDecode p = some r) :
    readRow p = r := read_prod read_tagged (read_prod read_tagged read_box) h

private def coversBits (p q : List Bool) : Bool :=
  decide (Covers (readFields decodeNat decodeNat p) (readRow q))

private def validBits (_ q : List Bool) : Bool :=
  decide (ValidRow (readRow q))

private def compatibleBits (p q : List Bool) : Bool :=
  decide (Compatible (readRow p) (readRow q))

private def coversAll (rs e : List Bool) : Bool := anyF coversBits e rs

private def compatibleAll (rs r : List Bool) : Bool := allF compatibleBits r rs

private def checkBits (es rs : List Bool) : Bool :=
  allF coversAll rs es && allF validBits rs rs && allF compatibleAll rs rs

private theorem check_bits {es rs : List Bool} {E : List (ℕ × ℕ)} {R : List (Row ℕ)}
    (he : bitDecode es = some E) (hr : bitDecode rs = some R) :
    checkBits es rs = true ↔ Certifies E R := by
  have cov : allF coversAll rs es =
      E.all (fun e => R.any (fun r => decide (Covers e r))) := by
    apply allF_decode he
    intro e a ha
    apply anyF_decode hr
    intro r b hb
    rw [coversBits, read_pair ha, read_row hb]
  have valid : allF validBits rs rs = R.all (fun r => decide (ValidRow r)) := by
    apply allF_decode hr
    intro r a ha
    rw [validBits, read_row ha]
  have compat : allF compatibleAll rs rs =
      R.all (fun r => R.all (fun s => decide (Compatible r s))) := by
    apply allF_decode hr
    intro r a ha
    apply allF_decode hr
    intro s b hb
    rw [compatibleBits, read_row ha, read_row hb]
  simp only [checkBits, cov, valid, compat, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Certifies]
  tauto

private theorem poly_nat_le {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (decodeNat (a s) ≤ decodeNat (b s))) := by
  simpa only [← decide_not, not_lt] using polyNotB (polyNatLt hb ha)

private theorem poly_first {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => firstFrame (f s)) := hf.comp polyFirstFrame

private theorem poly_after {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => afterFrame (f s)) := hf.comp polyAfterFrame

private theorem poly_covers : IsPolyTime (fun s => coversBits (firstFrame s) (afterFrame s)) := by
  simp only [coversBits, Covers, readFields, readRow, readTagged]
  repeat' first
    | exact polyFirstFrame
    | exact polyAfterFrame
    | apply combine Bool.and
    | apply polyNatEq
    | apply poly_first
    | apply poly_after

private theorem poly_valid : IsPolyTime (fun s => validBits (firstFrame s) (afterFrame s)) := by
  simp only [validBits, ValidRow, Valid, Attaches, Vertical, Horizontal, readRow, readTagged,
    readBox, readFields]
  repeat' first
    | exact polyAfterFrame
    | apply combine Bool.and
    | apply combine Bool.or
    | apply polyNatLt
    | apply poly_nat_le
    | apply polyNatEq
    | apply poly_first
    | apply poly_after

private theorem poly_compatible :
    IsPolyTime (fun s => compatibleBits (firstFrame s) (afterFrame s)) := by
  simp only [compatibleBits, Compatible, Agree, Separated, Avoids, readRow, readTagged,
    readBox, readFields, Prod.mk.injEq, ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  repeat' first
    | exact polyFirstFrame
    | exact polyAfterFrame
    | apply combine Bool.and
    | apply combine Bool.or
    | apply polyNotB
    | apply polyNatLt
    | apply poly_nat_le
    | apply polyNatEq
    | apply poly_first
    | apply poly_after

private theorem poly_check {es rs : List Bool → List Bool} (he : IsPolyTime es)
    (hr : IsPolyTime rs) : IsPolyTime (fun s => checkBits (es s) (rs s)) :=
  combine Bool.and
    (combine Bool.and
      (polyAllF (P := coversAll) (polyAnyF poly_covers polyAfterFrame polyFirstFrame) hr he)
      (polyAllF poly_valid hr hr))
    (polyAllF (P := compatibleAll) (polyAllF poly_compatible polyAfterFrame polyFirstFrame) hr hr)

open GraphColoring.Verification (gcCheck graphColoringDec_iff witnessBound)

-- Coloring with one color per vertex imposes only the graph's well-formedness conditions.
private def withColorCount (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ delimit (afterFrame x) ++ firstFrame x

private theorem with_color_count {x : List Bool} {i : WeakRectangleVisibilityInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (withColorCount x) =
      some (i.1, i.2, i.1) := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [withColorCount, List.append_assoc,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, Option.map_some, hn, he]

private theorem well_formed_iff {x : List Bool} {i : WeakRectangleVisibilityInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.graphColoringDec (withColorCount x) = true ↔ WellFormed i := by
  simp only [GraphColoring.graphColoringDec, with_color_count hx, decide_eq_true_eq]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    simpa only [GraphColoring.GraphColoringFeasible, Fintype.card_fin] using
      (GraphColoring.Graph (i.1, i.2, i.1)).colorable_of_fintype

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := WeakRectangleVisibilityInstance) p.1).isSome &&
  (bitDecode (α := List (Row ℕ)) (afterFrame p.2)).isSome &&
  gcCheck (withColorCount p.1) (firstFrame p.2) &&
  checkBits (afterFrame p.1) (afterFrame p.2)

private theorem poly_verify : IsPolyTime verify := by
  let f := StreamScan.unframeBits ∘ firstFrame
  let g := StreamScan.unframeBits ∘ afterFrame
  have hUnframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hf : IsPolyTime f := polyFirstFrame.comp hUnframe
  have hg : IsPolyTime g := polyAfterFrame.comp hUnframe
  have hPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hInst : PolyDecodable WeakRectangleVisibilityInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hPair)
  have hBox : PolyDecodable (Box ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hPair)
  have hTagged : PolyDecodable (Tagged ℕ) := polyDecodable_prod polyDecodable_nat hBox
  have hCert : PolyDecodable (List (Row ℕ)) :=
    polyDecodable_list (polyDecodable_prod hTagged (polyDecodable_prod hTagged hBox))
  have color : IsPolyTime withColorCount := by
    have h : withColorCount =
        fun x => delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x) :=
      funext fun _ => List.append_assoc _ _ _
    rw [h]
    exact polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)
  have hColor := (StreamScan.polyPair (hf.comp color) (hg.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hRaw : IsPolyTime (fun s => verify (f s, g s)) := by
    unfold verify
    exact combine Bool.and
      (combine Bool.and (combine Bool.and (hInst f hf) (hCert _ (poly_after hg))) hColor)
      (poly_check (poly_after hf) (poly_after hg))
  refine polyFromRaw hRaw fun ⟨x, w⟩ => ?_
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, f, g, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem encoded_pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem encoded_row_length (r : Row ℕ) (m : ℕ) (hu : r.1.1.size ≤ m)
    (hv : r.2.1.1.size ≤ m) (hb : ∀ x ∈ rowCoords r, x.size ≤ m) :
    (bitEncode r).length ≤ 81 * m + 80 := by
  obtain ⟨⟨u, a, b, c, d⟩, ⟨v, e, f, g, k⟩, l, p, q, t⟩ := r
  simp only [rowCoords, boxCoords, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at hb
  simp only [encoded_pair_length, BinaryNatEncoding.length_bitEncode]
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hk, hl, hp, hq, ht⟩ := hb
  dsimp only at hu hv
  omega

private theorem encoded_rows_bound (rs : List (Row ℕ)) (m : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ 81 * m + 80) :
    (bitEncode rs).length ≤ rs.length * (162 * m + 161) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have h₁ := h r List.mem_cons_self
    have h₂ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private noncomputable def bound : Polynomial ℕ := Polynomial.C 4096 * (Polynomial.X + 1) ^ 2

private theorem witness_length {x w : List Bool} {i : WeakRectangleVisibilityInstance}
    (hx : bitDecode x = some i) (hw : w.length ≤ witnessBound.eval (withColorCount x).length)
    {rs : List (Row ℕ)} (hlen : rs.length = i.2.length)
    (hr : ∀ r ∈ rs, r.1.1 < i.1 ∧ r.2.1.1 < i.1 ∧ ∀ a ∈ rowCoords r, a < 12 * i.2.length) :
    (delimit w ++ bitEncode rs).length ≤ bound.eval x.length := by
  have hl : rs.length ≤ x.length := hlen.le.trans (decoded_snd_list_length_le hx)
  have hFields : i.1.size ≤ x.length + 1 ∧ (withColorCount x).length ≤ 2 * x.length := by
    obtain ⟨n, es⟩ := i
    obtain ⟨p, t, rfl, hn, -⟩ := decoded_pair_parts hx
    have hSize : n.size ≤ p.length + 1 := by
      rw [← read_nat hn, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    simp only [withColorCount, firstFrame_delimit, afterFrame_delimit, List.length_append,
      length_delimit]
    omega
  have hRow (r : Row ℕ) (h : r ∈ rs) :
      (bitEncode r).length ≤ 81 * (13 * x.length + 1) + 80 := by
    obtain ⟨hu, hv, hc⟩ := hr r h
    apply encoded_row_length
    · exact (Nat.size_le_size hu.le).trans (hFields.1.trans (by omega))
    · exact (Nat.size_le_size hv.le).trans (hFields.1.trans (by omega))
    · intro a ha
      have h₁ : a ≤ 13 * x.length + 1 := by
        have h₂ := hc a ha
        omega
      exact Nat.size_le.mpr (h₁.trans_lt Nat.lt_two_pow_self)
  have hRows : (bitEncode rs).length ≤ x.length * (162 * (13 * x.length + 1) + 161) :=
    (encoded_rows_bound _ _ hRow).trans (Nat.mul_le_mul_right _ hl)
  rw [GraphColoring.Verification.eval_witnessBound] at hw
  have hColor : w.length ≤ 15 * (2 * x.length + 1) ^ 2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  simp only [bound, List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith only [hRows, hColor, Nat.zero_le x.length]

/-- **RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem weakRectangleVisibilityRecognition_mem_NP :
    weakRectangleVisibilityRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨bound, verify, poly_verify, fun x => ?_⟩
  cases hx : bitDecode (α := WeakRectangleVisibilityInstance) x with
  | none => simp [weakRectangleVisibilityRecognitionDec, hx, verify]
  | some i =>
    have he := (decode_pair_fields hx).2
    simp only [weakRectangleVisibilityRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hCheck, hLen, hBound⟩ := complete hw hf
      obtain ⟨w, hColorLen, hColor⟩ :=
        (graphColoringDec_iff _).mp ((well_formed_iff hx).mpr hw)
      have hc := (check_bits he (bitDecode_bitEncode rs)).mpr hCheck
      refine ⟨delimit w ++ bitEncode rs, witness_length hx hColorLen hLen hBound, ?_⟩
      simp only [verify, hx, Option.isSome_some, firstFrame_delimit, afterFrame_delimit,
        bitDecode_bitEncode, hColor, hc, Bool.and_self]
    · rintro ⟨w, -, hw⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hw
      obtain ⟨⟨hDec, hColor⟩, hPass⟩ := hw
      obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hDec
      refine ⟨?_, sound ((check_bits he hrs).mp hPass)⟩
      simp only [gcCheck, with_color_count hx] at hColor
      cases hc : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [hc] at hColor
      | some cs =>
        have hGood : GraphColoring.Verification.ok i.1 i.1 i.2 cs = true := by
          simpa only [hc] using hColor
        exact (GraphColoring.Verification.sound hGood).1

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
