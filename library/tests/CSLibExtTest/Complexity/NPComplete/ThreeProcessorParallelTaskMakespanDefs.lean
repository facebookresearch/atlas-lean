/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : ThreeProcessorParallelTaskMakespanInstance) :
    threeProcessorParallelTaskMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeProcessorParallelTaskMakespanFeasible i := by
  simp [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode]

/-- Two unit-time tasks of size `2` each; bound `K`. -/
private abbrev wide (K : ℕ) : ThreeProcessorParallelTaskMakespanInstance := ([(1, 2), (1, 2)], K)

/-- The tasks run one after the other, at times `0` and `1`. -/
private theorem wide_two_feasible : ThreeProcessorParallelTaskMakespanFeasible (wide 2) := by
  refine ⟨fun j => j, by decide, fun t => ?_⟩
  by_cases ht : t < 2
  · interval_cases t <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by
      have hp : ([(1, 2), (1, 2)].get j).1 = 1 := by fin_cases j <;> rfl
      have hj : (j : ℕ) < 2 := j.isLt
      dsimp only
      omega]
    simp

/-- Makespan `1` runs both tasks at time `0`, which needs `2 + 2 = 4 > 3` processors. -/
private theorem wide_one_infeasible : ¬ ThreeProcessorParallelTaskMakespanFeasible (wide 1) := by
  rintro ⟨s, hK, hcap⟩
  have hz : ∀ j, s j = 0 := fun j => by
    have h := hK j
    change s j + ([(1, 2), (1, 2)].get j).1 ≤ 1 at h
    have hp : ([(1, 2), (1, 2)].get j).1 = 1 := by fin_cases j <;> rfl
    omega
  have h := hcap 0
  simp only [hz] at h
  revert h
  decide

/-- The decision problem accepts the encoding of `wide 2`. -/
example : threeProcessorParallelTaskMakespanDec (bitEncode (wide 2)) = true := by
  have hw : WellFormed (wide 2) := by unfold WellFormed; decide
  simp [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode, hw, wide_two_feasible]

/-- It rejects the encoding of the well-formed instance `wide 1`. -/
example : WellFormed (wide 1) ∧
    threeProcessorParallelTaskMakespanDec (bitEncode (wide 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode, wide_one_infeasible]

/-- Three tasks of size `1` fit on the three processors at the same time. -/
example : ThreeProcessorParallelTaskMakespanFeasible ([(1, 1), (1, 1), (1, 1)], 1) := by
  refine ⟨fun _ => 0, by decide, fun t => ?_⟩
  by_cases ht : t < 1
  · interval_cases t
    decide
  · rw [Finset.filter_false_of_mem fun j _ => by
      have hp : ([(1, 1), (1, 1), (1, 1)].get j).1 = 1 := by fin_cases j <;> rfl
      dsimp only
      omega]
    simp

/-- Malformed: a task of size `0`. It takes no processor, so the feasibility predicate alone
accepts the instance; `WellFormed` is what rejects it. -/
example : ThreeProcessorParallelTaskMakespanFeasible ([(1, 0)], 1) ∧
    ¬ WellFormed (([(1, 0)], 1) : ThreeProcessorParallelTaskMakespanInstance) ∧
    threeProcessorParallelTaskMakespanDec
      (bitEncode (([(1, 0)], 1) : ThreeProcessorParallelTaskMakespanInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0)], 1) : ThreeProcessorParallelTaskMakespanInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, fun t => ?_⟩, hw, ?_⟩
  · change ∑ j ∈ _, ([(1, 0)].get j).2 ≤ 3
    rw [Finset.sum_eq_zero fun j _ => by fin_cases j; rfl]
    omega
  · simp [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of size `4`, and a task of processing time `0`. -/
example : ¬ WellFormed (([(1, 4)], 1) : ThreeProcessorParallelTaskMakespanInstance) ∧
    ¬ WellFormed (([(0, 1)], 1) : ThreeProcessorParallelTaskMakespanInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorParallelTaskMakespanDec [true] = false := by
  have h : bitDecode (α := ThreeProcessorParallelTaskMakespanInstance) [true] = none := rfl
  simp [threeProcessorParallelTaskMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan
