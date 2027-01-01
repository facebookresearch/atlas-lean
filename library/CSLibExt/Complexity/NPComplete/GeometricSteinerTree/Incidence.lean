/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Coordinates

/-! # The four neighbours of a junction -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Board (Adjacent)
open Label Choice Hole

variable {x : Input} {i j g : ℕ} {h : Hole} {l : Label}

private theorem contact (u : Pt) (hu : Board.gap u (0, 0) = 1)
    (hp : site h + u ∈ fibres x l) : Adjacent (fibres x) l (site h) := by
  refine ⟨_, hp, Board.unit_iff_gap.mpr ?_⟩
  simpa [RectilinearTravelingSalesman.rectilinearDist] using hu

private theorem mem_choice {p : Pt} {c : Prop} [Decidable c] {s t : Finset Pt} :
    p ∈ (if c then s else t) ↔ (c ∧ p ∈ s) ∨ (¬c ∧ p ∈ t) := by
  by_cases hc : c <;> simp [hc]

local macro "hit" z:term : tactic => `(tactic| (
  refine contact $z (by decide) ?_
  simp only [fibres, mem_shift, site, offset, origin, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, anchorPattern, leftPattern, rightPattern, hubPattern,
    wirePattern, spine, upper, upperArm, lower, acrossLeft, acrossRight, armLeft, armRight,
    hubBase, hubTop, stem, stemLong, first, middle, last, mem_extra, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_block, Prod.ext_iff, bottom, Bool.false_eq_true,
    ite_true, ite_false, mem_choice, Nat.add_sub_cancel]
  all_goals omega))

private theorem source_input (hg : g < x.2.length) :
    Adjacent (fibres x) (anchor 0 (3*g)) (site (source g)) := by
  have hl : 3*g < cols x := by unfold cols; omega
  hit (0,-1)

private theorem source_outputs (hl : l ∈ ports (source g)) :
    Adjacent (fibres x) l (site (source g)) := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · hit (-1,0)
  · hit (0,1)
  · hit (1,0)

private theorem seam_input (b : Bool) (hi : i < rows x) (hj : j ≤ cols x) :
    Adjacent (fibres x) (level x (i+1) j) (site (seam i j b)) := by
  rw [level]
  split
  · cases b <;> hit (0,1)
  · refine contact (0,1) (by decide) (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩)
    cases b <;> simp [mem_shift, cap, site, origin, mem_block] <;> omega

private theorem seam_outputs {b : Bool} (hl : l ∈ ports (seam i j b)) :
    Adjacent (fibres x) l (site (seam i j b)) := by
  cases b <;> simp only [ports, Finset.mem_insert, Finset.mem_singleton,
    Bool.false_eq_true, ite_false, ite_true] at hl <;> rcases hl with rfl | rfl | rfl
  · hit (0,-1)
  · hit (1,0)
  · hit (-1,0)
  · hit (0,-1)
  · hit (-1,0)
  · hit (1,0)

private theorem input_sw (x : Input) (i j : ℕ) :
    Adjacent (fibres x) (anchor i j) (site (wheel i j sw)) := by hit (-1,0)

private theorem input_se (x : Input) (i j : ℕ) :
    Adjacent (fibres x) (anchor i (j+1)) (site (wheel i j se)) := by
  refine contact (1,0) (by decide) ?_
  rw [fibres, mem_shift, anchorPattern]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  simp only [mem_block, site, origin, offset, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add]
  omega

private theorem input_nw (x : Input) (i j : ℕ) :
    Adjacent (fibres x) (anchor (i+1) j) (site (wheel i j nw)) := by hit (-1,0)

private theorem input_ne (x : Input) (i j : ℕ) :
    Adjacent (fibres x) (anchor (i+1) (j+1)) (site (wheel i j ne)) := by hit (1,0)

private theorem wheel_input {k : Choice} (hi : i < rows x) (hj : j < cols x)
    (hk : allowed x i j k) : Adjacent (fibres x) (parent x (wheel i j k)) (site (wheel i j k)) := by
  cases k with
  | sw => exact input_sw ..
  | se => exact input_se ..
  | nw => rw [parent, level, ite_eq_left hk.1]; exact input_nw ..
  | ne => rw [parent, level, ite_eq_left hk.1]; exact input_ne ..
  | we =>
    change dest x j = i at hk
    rw [parent, level]
    split
    · hit (0,1)
    · refine contact (0,1) (by decide) (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hj), ?_⟩)
      simp [mem_shift, cap, site, origin, offset, mem_block]; omega

private theorem wheel_sw (hl : l ∈ ports (wheel i j sw)) :
    Adjacent (fibres x) l (site (wheel i j sw)) := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · hit (1,0)
  · hit (0,-1)
  · hit (0,1)

private theorem wheel_se (hl : l ∈ ports (wheel i j se)) :
    Adjacent (fibres x) l (site (wheel i j se)) := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · hit (-1,0)
  · hit (0,-1)
  · hit (0,1)

private theorem wheel_nw (hk : i + 1 < rows x ∧ dest x j ≠ i) (hl : l ∈ ports (wheel i j nw)) :
    Adjacent (fibres x) l (site (wheel i j nw)) := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · hit (1,0)
  · hit (0,1)
  · hit (0,-1)

private theorem wheel_ne (hk : i + 1 < rows x ∧ dest x j ≠ i) (hl : l ∈ ports (wheel i j ne)) :
    Adjacent (fibres x) l (site (wheel i j ne)) := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · hit (-1,0)
  · hit (0,1)
  · hit (0,-1)

private theorem wheel_we (hj : j < cols x) (hk : dest x j = i) (hl : l ∈ ports (wheel i j we)) :
    Adjacent (fibres x) l (site (wheel i j we)) := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · hit (0,-1)
  · hit (-1,0)
  · hit (1,0)

/-- Each junction of `grid x` has a unit neighbour in the region of its parent. -/
theorem inputs_grid (h : Hole) (hh : h ∈ (grid x).holes) :
    Adjacent (fibres x) ((grid x).parent h) (site h) := by
  rw [mem_holes] at hh
  cases h with
  | source g => exact source_input hh
  | seam i j b => exact seam_input b hh.1 hh.2
  | wheel i j k => exact wheel_input hh.1 hh.2.1 hh.2.2

/-- Each junction of `grid x` has a unit neighbour in the region of each of its ports. -/
theorem outputs_grid (h : Hole) (hh : h ∈ (grid x).holes) (l : Label)
    (hl : l ∈ (grid x).ports h) : Adjacent (fibres x) l (site h) := by
  rw [mem_holes] at hh
  cases h with
  | source g => exact source_outputs hl
  | seam i j b => exact seam_outputs hl
  | wheel i j k =>
    cases k with
    | sw => exact wheel_sw hl
    | se => exact wheel_se hl
    | nw => exact wheel_nw hh.2.2 hl
    | ne => exact wheel_ne hh.2.2 hl
    | we => exact wheel_we hh.2.1 hh.2.2 hl

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
