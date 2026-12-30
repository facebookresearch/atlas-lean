/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Grid
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Dilation
import Mathlib.Data.Int.Interval

/-! # Coordinates of the switch board -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Label Hole Choice

/-- The lattice rectangle from corner `(a, b)` to corner `(c, d)`. -/
def block (a b c d : ℤ) : Finset Pt := Finset.Icc a c ×ˢ Finset.Icc b d

/-- The base point `(16 j, 14 i)` of the cell in row `i` and column `j`. -/
def origin (i j : ℕ) : Pt := (16*(j:ℤ), 14*(i:ℤ))

/-- The set `s` translated to the cell in row `i` and column `j`. -/
def shift (i j : ℕ) (s : Finset Pt) := s.image fun p => origin i j + p

/-- The set `s` if `p` holds, and the empty set otherwise. -/
def extra (p : Prop) [Decidable p] (s : Finset Pt) := if p then s else ∅

/-- The part shared by all `anchor` regions. -/
def spine := block (-4) (-3) 4 (-3) ∪ block (-1) (-2) (-1) (-1) ∪ block 1 (-2) 1 (-1)

/-- The part that all `anchor` regions above the first row add to `spine`. -/
def upper := block (-4) (-11) 4 (-11) ∪ block (-1) (-13) (-1) (-12) ∪
  block 1 (-13) 1 (-12) ∪ block 0 (-10) 0 (-4)

/-- The part of an `anchor` region above a row in which its column turns. -/
def upperArm := block 1 (-9) 8 (-9) ∪ {(8,-10)}

/-- The part of a first-row `anchor` region at the first column of a triple. -/
def lower := block 0 (-12) 0 (-4) ∪ block 1 (-12) 24 (-12) ∪ {(24,-11)}

/-- The part of the root region over one column. -/
def cap := block (-1) (-13) (-1) (-10) ∪ block 1 (-13) 1 (-10) ∪
  block (-1) (-9) 16 (-9) ∪ {(8,-10)}

/-- The part shared by all `left` regions. -/
def acrossLeft := block (-5) 0 (-2) 0 ∪ block (-5) (-2) (-5) 2

/-- The part shared by all `right` regions. -/
def acrossRight := block 2 0 5 0 ∪ block 5 (-2) 5 2

/-- The part of a `left` region in a row in which the previous column turns. -/
def armLeft := block (-6) 2 (-6) 3 ∪ {(-7,3)}

/-- The part of a `right` region in a row in which its column turns. -/
def armRight := block 6 2 6 3 ∪ {(7,3)}

/-- The part shared by all `hub` regions. -/
def hubBase := block 6 (-3) 10 (-3) ∪ block 8 (-2) 8 2

/-- The part of a `hub` region in a row, not the last, in which its column does not turn. -/
def hubTop := block 6 3 10 3

/-- The part shared by all `wire` regions. -/
def stem := block 5 (-5) 11 (-5) ∪ {(5,-4),(11,-4),(8,-6),(8,-7)}

/-- The part of a `wire` region above a row in which its column does not turn. -/
def stemLong := block 5 (-9) 11 (-9) ∪ {(5,-10),(11,-10),(8,-8)}

/-- The lower part of a first-row `wire` region at the first column of a triple. -/
def first := block 8 (-10) 8 (-8) ∪ block 9 (-10) 23 (-10)

/-- The lower part of a first-row `wire` region at the second column of a triple. -/
def middle := block 8 (-9) 8 (-8)

/-- The lower part of a first-row `wire` region at the third column of a triple. -/
def last := block 8 (-10) 8 (-8) ∪ block (-7) (-10) 7 (-10)

/-- The lower part of the first-row `wire` region of column `j`. -/
def bottom (j : ℕ) := if j % 3 = 0 then first else if j % 3 = 1 then middle else last

/-- The region of `anchor i j` before its translation to row `i` and column `j`. -/
def anchorPattern (x : Input) (i j : ℕ) := spine ∪
  if i = 0 then extra (j % 3 = 0 ∧ j < cols x) lower
  else upper ∪ extra (j < cols x ∧ dest x j = i-1) upperArm

/-- The region of `left i j` before its translation to row `i` and column `j`. -/
def leftPattern (x : Input) (i j : ℕ) := acrossLeft ∪
  extra (0 < j ∧ dest x (j-1) = i) armLeft

/-- The region of `right i j` before its translation to row `i` and column `j`. -/
def rightPattern (x : Input) (i j : ℕ) := acrossRight ∪
  extra (j < cols x ∧ dest x j = i) armRight

/-- The region of `hub i j` before its translation to row `i` and column `j`. -/
def hubPattern (x : Input) (i j : ℕ) := hubBase ∪
  extra (i+1 < rows x ∧ dest x j ≠ i) hubTop

/-- The region of `wire i j` before its translation to row `i` and column `j`. -/
def wirePattern (x : Input) (i j : ℕ) := stem ∪
  if i = 0 then bottom j else extra (dest x j ≠ i-1) stemLong

/-- The lattice region of each label. -/
def fibres (x : Input) : Label → Finset Pt
  | root => (Finset.range (cols x+1)).biUnion fun j => shift (rows x) j cap
  | anchor i j => shift i j (anchorPattern x i j)
  | bridge i j => shift i j {(0,0)}
  | left i j => shift i j (leftPattern x i j)
  | right i j => shift i j (rightPattern x i j)
  | hub i j => shift i j (hubPattern x i j)
  | wire i j => shift i j (wirePattern x i j)

/-- The place of each switch position relative to the base point of its cell. -/
def offset : Choice → Pt
  | sw => (5,-3)
  | se => (11,-3)
  | nw => (5,3)
  | ne => (11,3)
  | we => (8,3)

/-- The lattice point of each junction. -/
def site : Hole → Pt
  | source g => origin 0 (3*g) + (24,-10)
  | seam i j b => origin i j + (if b then (1,0) else (-1,0))
  | wheel i j k => origin i j + offset k

variable {x : Input} {i j : ℕ} {p : Pt} {s : Finset Pt}

/-- A point is in `shift i j s` iff subtracting `origin i j` gives a point of `s`. -/
theorem mem_shift : p ∈ shift i j s ↔ p - origin i j ∈ s := by
  rw [shift, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa
  · intro h; exact ⟨_, h, by simp⟩

/-- A point is in `block a b c d` iff its coordinates are in `[a, c]` and `[b, d]`. -/
theorem mem_block {a b c d : ℤ} : p ∈ block a b c d ↔
    (a ≤ p.1 ∧ p.1 ≤ c) ∧ b ≤ p.2 ∧ p.2 ≤ d := by simp [block]

/-- A point is in `extra a s` iff `a` holds and the point is in `s`. -/
theorem mem_extra {a : Prop} [Decidable a] : p ∈ extra a s ↔ a ∧ p ∈ s := by
  by_cases ha : a <;> simp [extra, ha]

private theorem test_preimage (c : Label) : ∃ a b, ∀ d, testLabel d = c → d = a ∨ d = b := by
  refine ⟨c, match c with | bridge i j => anchor i j | d => d, ?_⟩
  rintro d rfl
  cases d <;> simp [testLabel]

private theorem never_parent (h : Hole) (c : Label) (hc : listed x c) :
    testLabel c ≠ parent x h := by
  have h1 (i j : ℕ) : testLabel c ≠ anchor i j := by cases c <;> simp [testLabel]
  have h2 (i j : ℕ) : testLabel c ≠ level x i j := by
    rw [level]; split
    · exact h1 _ _
    · cases c <;> simp_all [testLabel, listed]
  cases h with
  | source g => exact h1 _ _
  | seam i j b => exact h2 _ _
  | wheel i j k => cases k <;> first | exact h1 _ _ | exact h2 _ _

/-- The switch board `grid x` satisfies `Board.Charge`. -/
theorem grid_charge (x : Input) : (grid x).Charge where
  limited := by
    intro d
    obtain ⟨a, b, h⟩ := test_preimage d
    have he : ((grid x).labels.filter fun c => (grid x).test c = d) ⊆ {a,b} := by
      intro c hc
      exact Finset.mem_insert.mpr ((h c (Finset.mem_filter.mp hc).2).imp_right
        Finset.mem_singleton.mpr)
    exact (Finset.card_le_card he).trans Finset.card_le_two
  no_parent := fun h _ c hc => never_parent h c (mem_labels.mp hc)
  inherited := by
    intro h _ c _ hm
    change testLabel c ∈ ports h at hm
    change c ∈ ports h
    cases c with
    | anchor i j =>
      cases h with
      | source g => simp [testLabel, ports] at hm
      | seam u v b => cases b <;> simpa [testLabel, ports] using hm
      | wheel i j k => cases k <;> simp [testLabel, ports] at hm
    | _ => exact hm

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
