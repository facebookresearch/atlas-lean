/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AcyclicPartitionUnitWeightsMemNP

/-!
# Tests for ACYCLIC PARTITION with unit weights and costs

A pair of opposite arcs is allowed in the input. Its endpoints must share a block to avoid a
quotient cycle, so changing just the block bound changes the answer.
-/

namespace CSLibExtTest.Complexity.NPComplete.AcyclicPartitionUnitWeightsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete AcyclicPartitionUnitWeights
open AcyclicPartition (AcyclicPartitionInstance quotientArc)

private def digon (b : ℕ) : AcyclicPartitionInstance := (2, [1, 1], [(0, 1, 1), (1, 0, 1)], b, 1)

example : acyclicPartitionUnitWeightsDec (bitEncode (digon 2)) = true := by
  classical
  simp only [acyclicPartitionUnitWeightsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed AcyclicPartition.WellFormed digon; decide, fun _ => 0, ?_, ?_, ?_⟩
  · intro b h
    obtain ⟨v, ⟨hne, a, _, ha, hv⟩, _⟩ := Relation.TransGen.head'_iff.mp h
    exact hne (ha.symm.trans hv)
  · intro b
    by_cases h : 0 = b
    · subst b; decide
    · simp [h, digon]
  · decide

example : acyclicPartitionUnitWeightsDec (bitEncode (digon 1)) = false := by
  classical
  simp only [acyclicPartitionUnitWeightsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, p, hac, hb, -⟩
  by_cases h : p 0 = p 1
  · have := hb (p 1)
    simp [digon, show Finset.range 2 = {0, 1} by decide, Finset.sum_filter, h] at this
  · have f : quotientArc (digon 1) p (p 0) (p 1) := ⟨h, (0, 1, 1), by decide, rfl, rfl⟩
    have r : quotientArc (digon 1) p (p 1) (p 0) := ⟨Ne.symm h, (1, 0, 1), by decide, rfl, rfl⟩
    exact hac _ (.tail (.single f) r)

example : ¬ WellFormed (1, [2], [], 1, 1) := by
  unfold WellFormed AcyclicPartition.WellFormed
  decide

example : ¬ WellFormed (2, [1, 1], [(0, 1, 2)], 1, 1) := by
  unfold WellFormed AcyclicPartition.WellFormed
  decide

-- The empty graph needs no block labels, but the empty string is not an encoded instance.
example : acyclicPartitionUnitWeightsDec
    (bitEncode ((0, [], [], 1, 1) : AcyclicPartitionInstance)) = true := by
  classical
  simp only [acyclicPartitionUnitWeightsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed AcyclicPartition.WellFormed; decide, id, ?_, ?_, by decide⟩
  · intro b h
    obtain ⟨_, ⟨_, a, ha, _⟩, _⟩ := Relation.TransGen.head'_iff.mp h
    exact List.not_mem_nil ha
  · simp

example : acyclicPartitionUnitWeightsDec [] = false := rfl

example : acyclicPartitionUnitWeightsDec ∈ Cslib.Complexity.NP :=
  acyclicPartitionUnitWeights_mem_NP

end CSLibExtTest.Complexity.NPComplete.AcyclicPartitionUnitWeightsMemNP
