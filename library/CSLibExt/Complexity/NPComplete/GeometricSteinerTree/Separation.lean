/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Coordinates

/-! # Separation of the regions of the diagram -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Label
open RectilinearTravelingSalesman (rectilinearDist)

variable {x : Input} {i j a b : ℕ} {p q : Pt}

private theorem mem_cond {c : Prop} [Decidable c] {s t : Finset Pt} :
    p ∈ (if c then s else t) ↔ (c ∧ p ∈ s) ∨ (¬c ∧ p ∈ t) := by
  by_cases hc : c <;> simp [hc]

private def Separate (x : Input) (c d : Label) : Prop :=
  c ∈ (grid x).all → d ∈ (grid x).all → ∀ p ∈ fibres x c, ∀ q ∈ fibres x d,
    Board.gap p q ≤ 1 → c = d

private theorem Separate.symm {c d : Label} (h : Separate x c d) : Separate x d c := by
  intro hd hc p hp q hq he
  exact (h hc hd _ hq _ hp (by unfold Board.gap rectilinearDist at *; omega)).symm

private theorem all_iff {c : Label} : c ∈ (grid x).all ↔ c = root ∨ listed x c := by
  rw [Board.all, Finset.mem_insert, mem_labels]; rfl

local macro "locate" h:ident : tactic => `(tactic|
  simp only [fibres, mem_shift, mem_cond, mem_extra, anchorPattern, leftPattern, rightPattern,
    hubPattern, wirePattern, bottom, spine, upper, upperArm, lower, cap, acrossLeft, acrossRight,
    armLeft, armRight, hubBase, hubTop, stem, stemLong, first, middle, last,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_block,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, origin] at $h:ident)

local macro "sep" : tactic => `(tactic| (
  intro hc hd p hp q hq he
  simp [all_iff, listed] at hc hd
  simp only [rectilinearDist] at he
  locate hp
  locate hq
  simp only [Label.anchor.injEq, Label.left.injEq, Label.right.injEq, Label.hub.injEq,
    Label.bridge.injEq, Label.wire.injEq, reduceCtorEq]
  omega))

private theorem wire_bounds (hp : p ∈ fibres x (wire i j)) :
    -10 ≤ p.2 - 14*(i:ℤ) ∧ p.2 - 14*(i:ℤ) ≤ -4 ∧
    ((5 ≤ p.1 - 16*(j:ℤ) ∧ p.1 - 16*(j:ℤ) ≤ 11 ∧ (i ≠ 0 ∨ p.2 ≥ -5)) ∨
      (p.1 = 16*(j:ℤ)+8 ∧ (p.2 = -10 → j % 3 ≠ 1)) ∨
      (i = 0 ∧ p.2 = -10 ∧ j % 3 = 0 ∧ 9 ≤ p.1 - 16*(j:ℤ) ∧ p.1 - 16*(j:ℤ) ≤ 23) ∨
      (i = 0 ∧ p.2 = -10 ∧ j % 3 = 2 ∧ -7 ≤ p.1 - 16*(j:ℤ) ∧ p.1 - 16*(j:ℤ) ≤ 7)) := by
  locate hp
  omega

private theorem sep_bridge_bridge : Separate x (bridge i j) (bridge a b) := by
  sep

private theorem sep_bridge_hub : Separate x (bridge i j) (hub a b) := by
  sep

private theorem sep_bridge_left : Separate x (bridge i j) (left a b) := by
  sep

private theorem sep_bridge_right : Separate x (bridge i j) (right a b) := by
  sep

private theorem sep_bridge_wire : Separate x (bridge i j) (wire a b) := by
  sep

private theorem sep_bridge_anchor : Separate x (bridge i j) (anchor a b) := by
  sep

private theorem sep_bridge_root : Separate x (bridge i j) root := by
  intro hc _ p hp q hq he
  obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
  simp [all_iff, listed] at hc
  locate hp
  locate hq'
  simp only [rectilinearDist] at he
  exfalso
  omega

private theorem sep_hub_hub : Separate x (hub i j) (hub a b) := by
  sep

private theorem sep_hub_left : Separate x (hub i j) (left a b) := by
  have eq : j ≠ (b-1) ∨ dest x j = dest x (b-1) := by by_cases h : j = (b-1) <;> simp [h]
  sep

private theorem sep_hub_right : Separate x (hub i j) (right a b) := by
  have eq : j ≠ b ∨ dest x j = dest x b := by by_cases h : j = b <;> simp [h]
  sep

private theorem sep_hub_wire : Separate x (hub i j) (wire a b) := by
  sep

private theorem sep_hub_anchor : Separate x (hub i j) (anchor a b) := by
  have eq : j ≠ b ∨ dest x j = dest x b := by by_cases h : j = b <;> simp [h]
  sep

private theorem sep_hub_root : Separate x (hub i j) root := by
  intro hc _ p hp q hq he
  obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
  simp [all_iff, listed] at hc
  locate hp
  locate hq'
  simp only [rectilinearDist] at he
  exfalso
  omega

private theorem sep_left_left : Separate x (left i j) (left a b) := by
  sep

private theorem sep_left_right : Separate x (left i j) (right a b) := by
  sep

private theorem sep_left_wire : Separate x (left i j) (wire a b) := by
  sep

private theorem sep_left_anchor : Separate x (left i j) (anchor a b) := by
  sep

private theorem sep_left_root : Separate x (left i j) root := by
  intro hc _ p hp q hq he
  obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
  simp [all_iff, listed] at hc
  locate hp
  locate hq'
  simp only [rectilinearDist] at he
  exfalso
  omega

private theorem sep_right_right : Separate x (right i j) (right a b) := by
  sep

private theorem sep_right_wire : Separate x (right i j) (wire a b) := by
  sep

private theorem sep_right_anchor : Separate x (right i j) (anchor a b) := by
  sep

private theorem sep_right_root : Separate x (right i j) root := by
  intro hc _ p hp q hq he
  obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
  simp [all_iff, listed] at hc
  locate hp
  locate hq'
  simp only [rectilinearDist] at he
  exfalso
  omega

private theorem sep_wire_wire : Separate x (wire i j) (wire a b) := by
  intro _ _ p hp q hq he
  have h₁ := wire_bounds hp
  have h₂ := wire_bounds hq
  simp only [rectilinearDist] at he
  rw [Label.wire.injEq]
  omega

private theorem sep_wire_anchor : Separate x (wire i j) (anchor a b) := by
  have eq : j ≠ b ∨ dest x j = dest x b := by by_cases h : j = b <;> simp [h]
  sep

private theorem sep_wire_root : Separate x (wire i j) root := by
  intro hc _ p hp q hq he
  obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
  simp [all_iff, listed] at hc
  locate hp
  locate hq'
  simp only [rectilinearDist] at he
  exfalso
  omega

private theorem sep_anchor_anchor : Separate x (anchor i j) (anchor a b) := by
  sep

private theorem sep_anchor_root : Separate x (anchor i j) root := by
  intro hc _ p hp q hq he
  obtain ⟨b, hb, hq'⟩ := Finset.mem_biUnion.mp hq
  simp [all_iff, listed] at hc
  locate hp
  locate hq'
  simp only [rectilinearDist] at he
  exfalso
  omega

/-- Points in two different regions of `grid x` have `gap` greater than one. -/
theorem separated (x : Input) (c : Label) (hc : c ∈ (grid x).all) (d : Label)
    (hd : d ∈ (grid x).all) : ∀ p ∈ fibres x c, ∀ q ∈ fibres x d, Board.gap p q ≤ 1 → c = d := by
  suffices Separate x c d from this hc hd
  cases c <;> cases d
  · exact fun _ _ _ _ _ _ _ => rfl
  · exact sep_anchor_root.symm
  · exact sep_bridge_root.symm
  · exact sep_left_root.symm
  · exact sep_right_root.symm
  · exact sep_hub_root.symm
  · exact sep_wire_root.symm
  · exact sep_anchor_root
  · exact sep_anchor_anchor
  · exact sep_bridge_anchor.symm
  · exact sep_left_anchor.symm
  · exact sep_right_anchor.symm
  · exact sep_hub_anchor.symm
  · exact sep_wire_anchor.symm
  · exact sep_bridge_root
  · exact sep_bridge_anchor
  · exact sep_bridge_bridge
  · exact sep_bridge_left
  · exact sep_bridge_right
  · exact sep_bridge_hub
  · exact sep_bridge_wire
  · exact sep_left_root
  · exact sep_left_anchor
  · exact sep_bridge_left.symm
  · exact sep_left_left
  · exact sep_left_right
  · exact sep_hub_left.symm
  · exact sep_left_wire
  · exact sep_right_root
  · exact sep_right_anchor
  · exact sep_bridge_right.symm
  · exact sep_left_right.symm
  · exact sep_right_right
  · exact sep_hub_right.symm
  · exact sep_right_wire
  · exact sep_hub_root
  · exact sep_hub_anchor
  · exact sep_bridge_hub.symm
  · exact sep_hub_left
  · exact sep_hub_right
  · exact sep_hub_hub
  · exact sep_hub_wire
  · exact sep_wire_root
  · exact sep_wire_anchor
  · exact sep_bridge_wire.symm
  · exact sep_left_wire.symm
  · exact sep_right_wire.symm
  · exact sep_hub_wire.symm
  · exact sep_wire_wire

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
