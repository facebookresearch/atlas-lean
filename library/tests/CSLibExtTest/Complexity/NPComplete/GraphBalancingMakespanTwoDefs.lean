/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphBalancingMakespanTwoDefs

namespace MetaMathlibExt.Complexity.NPComplete.GraphBalancingMakespanTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by `k` parallel edges of weight `2`. -/
private abbrev parallel (k : ℕ) : GraphBalancingMakespanTwoInstance :=
  (2, List.replicate k (0, 1, 2))

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GraphBalancingMakespanTwoInstance) :
    graphBalancingMakespanTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphBalancingMakespanTwoFeasible i := by
  simp [graphBalancingMakespanTwoDec, bitDecode_bitEncode]

/-- The choice `true` points an edge at its second endpoint, `false` at its first; the load of
a vertex sums the weights of the edges pointing at it. -/
example : head (0, 1, 2) true = 1 ∧ head (0, 1, 2) false = 0 ∧
    load (parallel 2) (fun j => j.1 = 0) 1 = 2 ∧ load (parallel 2) (fun _ => true) 1 = 4 := by
  decide

/-- Orienting the two edges in opposite directions loads each vertex with `2`. -/
private theorem parallel_two_feasible : GraphBalancingMakespanTwoFeasible (parallel 2) :=
  ⟨fun j => j.1 = 0, by decide⟩

/-- Three edges of weight `2` put a load of at least `4` on one of the two vertices. -/
private theorem parallel_three_infeasible :
    ¬ GraphBalancingMakespanTwoFeasible (parallel 3) := by
  unfold GraphBalancingMakespanTwoFeasible load head; decide

/-- The decision problem accepts the encoding of two parallel edges. -/
example : graphBalancingMakespanTwoDec (bitEncode (parallel 2)) = true := by
  have hw : WellFormed (parallel 2) := by unfold WellFormed; decide
  simp [graphBalancingMakespanTwoDec, bitDecode_bitEncode, hw, parallel_two_feasible]

/-- It rejects the encoding of the well-formed instance with three parallel edges. -/
example : WellFormed (parallel 3) ∧
    graphBalancingMakespanTwoDec (bitEncode (parallel 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [graphBalancingMakespanTwoDec, bitDecode_bitEncode, parallel_three_infeasible]

/-- Malformed but feasible: an edge of weight `0` loads nothing, and an endpoint outside the
vertices takes its load out of the count; the decision problem rejects both instances only
through `WellFormed`. -/
example : GraphBalancingMakespanTwoFeasible (2, [(0, 1, 0)]) ∧
    ¬ WellFormed ((2, [(0, 1, 0)]) : GraphBalancingMakespanTwoInstance) ∧
    GraphBalancingMakespanTwoFeasible (2, [(0, 5, 2), (0, 5, 2)]) ∧
    ¬ WellFormed ((2, [(0, 5, 2), (0, 5, 2)]) : GraphBalancingMakespanTwoInstance) ∧
    graphBalancingMakespanTwoDec
      (bitEncode ((2, [(0, 1, 0)]) : GraphBalancingMakespanTwoInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1, 0)]) : GraphBalancingMakespanTwoInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => true, by decide⟩, hw, ⟨fun _ => true, by decide⟩,
    by unfold WellFormed; decide, ?_⟩
  simp [graphBalancingMakespanTwoDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : graphBalancingMakespanTwoDec [true] = false := by
  have h : bitDecode (α := GraphBalancingMakespanTwoInstance) [true] = none := rfl
  simp [graphBalancingMakespanTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphBalancingMakespanTwo
