/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphPartitioningDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphPartitioningInstance) :
    graphPartitioningDec (bitEncode i) = true ↔ WellFormed i ∧ GraphPartitioningFeasible i := by
  simp [graphPartitioningDec, bitDecode_bitEncode]

/-- Two unit-weight vertices joined by an edge of length `5`, with block bound `K` and cut bound
`J`. -/
private abbrev pair (K J : ℕ) : GraphPartitioningInstance := (2, [1, 1], [(0, 1, 5)], K, J)

/-- With `K = 2` both vertices fit in one block and nothing is cut: the decision problem accepts. -/
example : graphPartitioningDec (bitEncode (pair 2 1)) = true := by
  have hw : WellFormed (pair 2 1) := by unfold WellFormed; decide
  have hf : GraphPartitioningFeasible (pair 2 1) := by
    refine ⟨fun _ => 0, fun b => ?_, by simp⟩
    rw [Finset.sum_filter]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    split_ifs <;> subst_vars <;> simp_all
  simp [graphPartitioningDec, bitDecode_bitEncode, hw, hf]

/-- With `K = 1` the two vertices need different blocks, which cuts the edge of length `5 > 1`: the
decision problem rejects. -/
example : WellFormed (pair 1 1) ∧ graphPartitioningDec (bitEncode (pair 1 1)) = false := by
  have hf : ¬ GraphPartitioningFeasible (pair 1 1) := by
    rintro ⟨c, hK, hJ⟩
    by_cases h : c 0 = c 1
    · have := hK (c 0)
      simp [Finset.sum_filter, Finset.sum_range_succ, h] at this
    · simp [h] at hJ
  exact ⟨by unfold WellFormed; decide, by simp [graphPartitioningDec, bitDecode_bitEncode, hf]⟩

/-- A single vertex with cut bound `0` is feasible (nothing is cut), but `J` must be positive. -/
example : GraphPartitioningFeasible ((1, [1], [], 1, 0) : GraphPartitioningInstance) ∧
    ¬ WellFormed ((1, [1], [], 1, 0) : GraphPartitioningInstance) := by
  refine ⟨⟨fun _ => 0, fun b => ?_, by simp⟩, by unfold WellFormed; decide⟩
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> subst_vars <;> simp_all

/-- An edge of length `0` costs nothing to cut, so separating the two vertices meets `K = 1`, but
edge lengths must be positive. -/
example : GraphPartitioningFeasible ((2, [1, 1], [(0, 1, 0)], 1, 1) : GraphPartitioningInstance) ∧
    ¬ WellFormed ((2, [1, 1], [(0, 1, 0)], 1, 1) : GraphPartitioningInstance) := by
  refine ⟨⟨fun v => v, fun b => ?_, by simp⟩, by unfold WellFormed; decide⟩
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> subst_vars <;> simp_all

/-- A vertex of weight `0` fits any block, but vertex weights must be positive. -/
example : GraphPartitioningFeasible ((1, [0], [], 1, 1) : GraphPartitioningInstance) ∧
    ¬ WellFormed ((1, [0], [], 1, 1) : GraphPartitioningInstance) :=
  ⟨⟨fun _ => 0, fun b => by simp, by simp⟩, by unfold WellFormed; decide⟩

/-- The same edge listed in both orientations is malformed. -/
example : ¬ WellFormed ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 2) : GraphPartitioningInstance) := by
  unfold WellFormed; decide

/-- One weight per vertex is required: an extra weight is malformed. -/
example : ¬ WellFormed ((1, [1, 1], [], 1, 1) : GraphPartitioningInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphPartitioningDec [true] = false := by
  have h : bitDecode (α := GraphPartitioningInstance) [true] = none := rfl
  simp [graphPartitioningDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioning
