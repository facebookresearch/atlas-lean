/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultiRobotPathPlanningMakespanInstance) :
    multiRobotPathPlanningMakespanDec (bitEncode i) = true ↔ WellFormed i ∧ MultiRobotPathPlanningMakespanFeasible i := by
  simp [multiRobotPathPlanningMakespanDec, bitDecode_bitEncode]

/-- One robot moving from `0` to `1`. -/
private abbrev move (T : ℕ) : MultiRobotPathPlanningMakespanInstance := (2, [(0, 1)], [(0, 1)], T)

/-- `start` and `goal` read the two vertices of a robot's pair. -/
example : start (move 1) ⟨0, Nat.zero_lt_one⟩ = 0 ∧ goal (move 1) ⟨0, Nat.zero_lt_one⟩ = 1 :=
  ⟨rfl, rfl⟩

/-- The robot crosses the edge `0 - 1` in one step. -/
example : multiRobotPathPlanningMakespanDec (bitEncode (move 1)) = true := by
  have : Subsingleton (Fin (numRobots (move 1))) := inferInstanceAs (Subsingleton (Fin 1))
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 1, le_rfl,
    fun k _ => if k = 0 then 0 else 1, fun r => ?_, fun r => ?_, fun k _ r s _ => ?_,
    fun k hk r => ?_⟩
  · obtain rfl : r = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    rfl
  · obtain rfl : r = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    rfl
  · exact Subsingleton.elim r s
  · obtain rfl : k = 0 := by omega
    refine ⟨Or.inr (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]), fun _ => ?_⟩
    exact .free r (by simp) fun s hs => absurd (Subsingleton.elim s r) hs

/-- Makespan `0` leaves the robot at its start `0`, not at its goal `1`. -/
example :
    WellFormed (move 0) ∧ multiRobotPathPlanningMakespanDec (bitEncode (move 0)) = false := by
  have hf : ¬ MultiRobotPathPlanningMakespanFeasible (move 0) := by
    rintro ⟨ζ, hζ, S, h0, hg, -⟩
    have : Subsingleton (Fin (numRobots (move 0))) := inferInstanceAs (Subsingleton (Fin 1))
    obtain rfl : ζ = 0 := Nat.le_zero.mp hζ
    have h0' := h0 ⟨0, Nat.zero_lt_one⟩
    have hg' := hg ⟨0, Nat.zero_lt_one⟩
    simp only [start, goal] at h0' hg'
    simp_all
  exact ⟨by unfold WellFormed; decide,
    by simp [multiRobotPathPlanningMakespanDec, bitDecode_bitEncode, hf]⟩

/-- As many robots as vertices is malformed, although a robot already at its goal needs no
move. -/
example :
    MultiRobotPathPlanningMakespanFeasible
        ((1, [], [(0, 0)], 0) : MultiRobotPathPlanningMakespanInstance) ∧
      multiRobotPathPlanningMakespanDec
        (bitEncode ((1, [], [(0, 0)], 0) : MultiRobotPathPlanningMakespanInstance)) = false := by
  have : Subsingleton (Fin (numRobots ((1, [], [(0, 0)], 0) :
      MultiRobotPathPlanningMakespanInstance))) := inferInstanceAs (Subsingleton (Fin 1))
  have hw : ¬ WellFormed ((1, [], [(0, 0)], 0) : MultiRobotPathPlanningMakespanInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨0, le_rfl, fun _ _ => 0, fun r => ?_, fun r => ?_, fun k _ r s _ => ?_,
    fun k hk => absurd hk (Nat.not_lt_zero _)⟩,
    by simp [multiRobotPathPlanningMakespanDec, bitDecode_bitEncode, hw]⟩
  · obtain rfl : r = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    rfl
  · obtain rfl : r = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    rfl
  · exact Subsingleton.elim r s

/-- Two robots with the same start are malformed. -/
example : ¬ WellFormed ((3, [], [(0, 1), (0, 2)], 1) : MultiRobotPathPlanningMakespanInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiRobotPathPlanningMakespanDec [true] = false := by
  have h : bitDecode (α := MultiRobotPathPlanningMakespanInstance) [true] = none := rfl
  simp [multiRobotPathPlanningMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
