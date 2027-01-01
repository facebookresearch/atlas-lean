/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Board
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Routing
import Mathlib.Data.Finset.Prod

/-! # A rectangular board of switches and bridges -/

@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing

/-- The labels of the switch board: its root and six families indexed by row and column. -/
inductive Label
  | root
  | anchor (i j : ℕ)
  | bridge (i j : ℕ)
  | left (i j : ℕ)
  | right (i j : ℕ)
  | hub (i j : ℕ)
  | wire (i j : ℕ)
  deriving DecidableEq

/-- The five positions of a switch, each named by the two sides that it contacts. -/
inductive Choice
  | sw | se | nw | ne | we
  deriving DecidableEq, Inhabited

/-- The junctions of the switch board: sources of triples, seams and switch positions. -/
inductive Hole
  | source (g : ℕ)
  | seam (i j : ℕ) (right : Bool)
  | wheel (i j : ℕ) (k : Choice)
  deriving DecidableEq

open Label Choice Hole

/-- Whether a switch position may be used in row `i` and column `j`. -/
def allowed (x : Input) (i j : ℕ) : Choice → Prop
  | sw | se => True
  | nw | ne => i + 1 < rows x ∧ dest x j ≠ i
  | we => dest x j = i

/-- Whether a junction occurs in the switch board of `x`. -/
def valid (x : Input) : Hole → Prop
  | source g => g < x.2.length
  | seam i j _ => i < rows x ∧ j ≤ cols x
  | wheel i j k => i < rows x ∧ j < cols x ∧ allowed x i j k

/-- The three labels that a junction joins to its parent. -/
def ports : Hole → Finset Label
  | source g => {wire 0 (3*g), wire 0 (3*g+1), wire 0 (3*g+2)}
  | seam i j b => {anchor i j, bridge i j, if b then right i j else left i j}
  | wheel i j k => insert (hub i j) (match k with
    | sw => {wire i j, right i j}
    | se => {wire i j, left i (j+1)}
    | nw => {wire (i+1) j, right i j}
    | ne => {wire (i+1) j, left i (j+1)}
    | we => {right i j, left i (j+1)})

/-- The anchor in row `i` and column `j`, or the root if `x` has no row `i`. -/
def level (x : Input) (i j : ℕ) := if i < rows x then anchor i j else root

/-- The label to which a junction joins its ports. -/
def parent (x : Input) : Hole → Label
  | source g => anchor 0 (3*g)
  | seam i j _ => level x (i+1) j
  | wheel i j k => match k with
    | sw => anchor i j
    | se => anchor i (j+1)
    | nw | we => level x (i+1) j
    | ne => level x (i+1) (j+1)

/-- The rank: `0` for the root, `rows x - i` for anchors in row `i`, and `rows x + 1` otherwise. -/
def rank (x : Input) : Label → ℕ
  | root => 0
  | anchor i _ => rows x - i
  | _ => rows x + 1

/-- The label tested in place of a label: the bridge for an anchor, otherwise the label itself. -/
def testLabel : Label → Label
  | anchor i j => bridge i j
  | c => c

private def rect (m n : ℕ) (f : ℕ → ℕ → Label) :=
  ((Finset.range m) ×ˢ (Finset.range n)).image fun z => f z.1 z.2

/-- The labels of the switch board of `x` other than its root. -/
@[no_expose] def labels (x : Input) :=
  rect (rows x) (cols x + 1) anchor ∪ rect (rows x) (cols x + 1) bridge ∪
  rect (rows x) (cols x + 1) left ∪ rect (rows x) (cols x + 1) right ∪
  rect (rows x) (cols x) hub ∪ rect (rows x) (cols x) wire

open Classical in
/-- The junctions that occur in the switch board of `x`. -/
noncomputable def holes (x : Input) : Finset Hole :=
  ((Finset.range x.2.length).image source ∪
   ((Finset.range (rows x)) ×ˢ (Finset.range (cols x + 1))).biUnion fun z =>
    {seam z.1 z.2 false, seam z.1 z.2 true, wheel z.1 z.2 sw, wheel z.1 z.2 se,
      wheel z.1 z.2 nw, wheel z.1 z.2 ne, wheel z.1 z.2 we}).filter (valid x)

/-- The switch board of `x`. -/
noncomputable def grid (x : Input) : Board Label Hole :=
  ⟨root, labels x, holes x, ports, parent x, rank x, testLabel⟩

/-- The number `rows x * (2 * cols x + 1) + x.1` of points that may be added. -/
def budget (x : Input) := rows x * (2 * cols x + 1) + x.1

variable {x : Input} {i j g : ℕ} {k : Choice}

/-- The junctions of `grid x` are those that are `valid` for `x`. -/
@[simp] theorem mem_holes {h : Hole} : h ∈ (grid x).holes ↔ valid x h := by
  classical
  change h ∈ holes x ↔ _
  rw [holes, Finset.mem_filter, and_iff_right_of_imp]
  intro hh
  cases h with
  | source g => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hh))
  | seam i j b =>
    obtain ⟨hi, hj⟩ := hh
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, ?_⟩
    cases b <;> simp
  | wheel i j k =>
    obtain ⟨hi, hj, _⟩ := hh
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)⟩, ?_⟩
    cases k <;> simp

/-- Whether a label is a non-root label of the switch board of `x`. -/
def listed (x : Input) : Label → Prop
  | root => False
  | anchor i j | bridge i j | left i j | right i j => i < rows x ∧ j ≤ cols x
  | hub i j | wire i j => i < rows x ∧ j < cols x

/-- The labels of `grid x` are those that are `listed` for `x`. -/
@[simp] theorem mem_labels {c : Label} : c ∈ (grid x).labels ↔ listed x c := by
  change c ∈ labels x ↔ _
  cases c <;> simp [labels, rect, listed]

private theorem rect_card (m n : ℕ) (f : ℕ → ℕ → Label)
    (hf : ∀ i j a b, f i j = f a b → i = a ∧ j = b) : (rect m n f).card = m * n := by
  rw [rect, Finset.card_image_of_injective _ (by
    intro x y he; exact Prod.ext (hf _ _ _ _ he).1 (hf _ _ _ _ he).2), Finset.card_product,
    Finset.card_range, Finset.card_range]

private theorem rect_add (s : Finset Label) (m n : ℕ) (f : ℕ → ℕ → Label)
    (hf : ∀ i j a b, f i j = f a b → i = a ∧ j = b)
    (hn : ∀ i j, f i j ∉ s) : (s ∪ rect m n f).card = s.card + m*n := by
  rw [Finset.card_union_of_disjoint, rect_card m n f hf]
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc'
  exact hn _ _ hc

/-- The number of labels of `grid x`, its root not counted, is `3 * budget x`. -/
theorem card_grid (x : Input) : (grid x).labels.card = 3 * budget x := by
  change (labels x).card = _
  unfold labels
  rw [rect_add _ _ _ wire (by simp) (by simp [rect]),
    rect_add _ _ _ hub (by simp) (by simp [rect]),
    rect_add _ _ _ right (by simp) (by simp [rect]),
    rect_add _ _ _ left (by simp) (by simp [rect]),
    rect_add _ _ _ bridge (by simp) (by simp [rect]),
    rect_card _ _ anchor (by simp)]
  unfold budget rows
  ring

/-- If `0 < rows x`, then `grid x` is a correct board. -/
theorem grid_correct (hm : 0 < rows x) : (grid x).Correct where
  outside := by simp [listed, show (grid x).root = root from rfl]
  test_mem := by
    intro c hc
    change testLabel c ∈ (grid x).labels
    cases c <;> simp_all [testLabel, listed]
  three := by
    intro h _
    change (ports h).card = 3
    cases h with
    | source g => simp [ports]
    | seam i j b => cases b <;> simp [ports]
    | wheel i j k => cases k <;> simp [ports]
  subset := by
    intro h hh c hc
    rw [mem_holes] at hh
    rw [mem_labels]
    change c ∈ ports h at hc
    cases h with
    | source g =>
      simp only [valid] at hh
      simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp only [listed, cols] <;> omega
    | seam i j b =>
      cases b <;> simp only [ports, Finset.mem_insert, Finset.mem_singleton,
        Bool.false_eq_true, ite_false, ite_true] at hc <;>
        rcases hc with rfl | rfl | rfl <;> exact hh
    | wheel i j k =>
      cases k <;> simp only [ports, valid, allowed, Finset.mem_insert,
        Finset.mem_singleton] at hc hh <;>
        rcases hc with rfl | rfl | rfl <;> simp only [listed] <;> omega
  parent_mem := by
    intro h hh
    rw [mem_holes] at hh
    change parent x h ∈ insert root (grid x).labels
    cases h with
    | source g => simp only [valid] at hh; simp [parent, listed, hm, cols]; omega
    | seam i j b =>
      simp only [valid] at hh
      simp only [parent, level]; split <;> simp [listed]; omega
    | wheel i j k =>
      cases k <;> simp only [valid, allowed] at hh <;>
        simp only [parent, level] <;> try split
      all_goals simp [listed]
      all_goals omega
  lower := by
    intro h hh c hc
    rw [mem_holes] at hh
    change c ∈ ports h at hc
    change rank x (parent x h) < rank x c
    cases h with
    | source g =>
      simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp [rank, parent]
    | seam i j b =>
      simp only [valid] at hh
      cases b <;> simp only [ports, Finset.mem_insert, Finset.mem_singleton,
        Bool.false_eq_true, ite_false, ite_true] at hc <;> rcases hc with rfl | rfl | rfl <;>
        simp only [parent, level] <;> split <;> simp only [rank] <;> omega
    | wheel i j k =>
      cases k <;> simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hc <;>
        rcases hc with rfl | rfl | rfl <;>
        simp only [parent, level] <;> try split
      all_goals simp only [rank]; omega

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
