/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SnakeCubeDefs

namespace MetaMathlibExt.Complexity.NPComplete.SnakeCube

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SnakeCubeInstance) :
    snakeCubeDec (bitEncode i) = true ↔ WellFormed i ∧ SnakeCubeFeasible i := by
  simp [snakeCubeDec, bitDecode_bitEncode]

/-- The opposite face keeps the axis and flips the sign. -/
example : opp (1, true) = (1, false) := rfl

/-- Moving up along axis `0` in the `2 × 2 × 2` cube. -/
example : Across (N := 2) (fun _ => 0) (0, true) (fun j => if j = 0 then 1 else 0) := by
  unfold Across; decide

/-- A cell two steps away is not across any face. -/
example : ¬ Across (N := 3) (fun _ => 0) (0, true) (fun j => if j = 0 then 2 else 0) := by
  unfold Across; decide

/-- Moving along axis `0` leaves the other coordinates alone. -/
example : ¬ Across (N := 2) (fun _ => 0) (0, true) (fun _ => 1) := by
  unfold Across; decide

/-- The single straight cube fills the `1 × 1 × 1` cube, entering and leaving through opposite
faces. -/
private theorem one_straight : SnakeCubeFeasible (1, [false]) := by
  refine ⟨fun _ _ => 0, fun _ => (0, true), fun _ => (0, false), ⟨fun a b _ => ?_, fun y => ?_⟩,
    fun k h => ?_, fun k => ?_⟩
  · have ha := a.2; have hb := b.2; simp only [one_pow] at ha hb; exact Fin.ext (by omega)
  · exact ⟨⟨0, by simp⟩, funext fun j => Subsingleton.elim _ _⟩
  · simp at h
  · simp [opp]

/-- The single turn cube fills it too, leaving through a face on another axis. -/
private theorem one_turn : SnakeCubeFeasible (1, [true]) := by
  refine ⟨fun _ _ => 0, fun _ => (0, true), fun _ => (1, true), ⟨fun a b _ => ?_, fun y => ?_⟩,
    fun k h => ?_, fun k => ?_⟩
  · have ha := a.2; have hb := b.2; simp only [one_pow] at ha hb; exact Fin.ext (by omega)
  · exact ⟨⟨0, by simp⟩, funext fun j => Subsingleton.elim _ _⟩
  · simp at h
  · simp

/-- The one-cube instances are well formed. -/
private theorem one_wellFormed : WellFormed (1, [false]) ∧ WellFormed (1, [true]) := by
  unfold WellFormed; decide

/-- The decision problem accepts both one-cube puzzles. -/
example : snakeCubeDec (bitEncode ((1, [false]) : SnakeCubeInstance)) = true ∧
    snakeCubeDec (bitEncode ((1, [true]) : SnakeCubeInstance)) = true := by
  simp [snakeCubeDec, one_wellFormed, one_straight, one_turn]

/-- The puzzle must have `N³` symbols, and `N` must be positive. -/
example : ¬ WellFormed (2, [true]) ∧ ¬ WellFormed (0, []) ∧
    WellFormed (2, List.replicate 8 true) := by
  unfold WellFormed; decide

/-- A puzzle with too few symbols is rejected. -/
example : snakeCubeDec (bitEncode ((2, [true]) : SnakeCubeInstance)) = false := by
  have h : ¬ WellFormed (2, [true]) := by unfold WellFormed; decide
  simp [snakeCubeDec, h]

/-- The empty bit string decodes to no instance. -/
example : snakeCubeDec [] = false := by
  have h : bitDecode (α := SnakeCubeInstance) [] = none := rfl
  simp [snakeCubeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SnakeCube
