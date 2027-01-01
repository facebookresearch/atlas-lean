/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# GRAPH PARTITIONING with unit weights and fixed `K ≥ 3` is NP-complete: tests

The complete graph on four vertices with cut bound `2` is a yes-instance for `K = 4`, where one
block holds every vertex, and a no-instance for `K = 3`, where every partition cuts at least three
edges. So the verifiers that membership in NP gives for these two bounds answer differently on it.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK

private abbrev completeFour : FixedBoundInstance :=
  (4, [1, 1, 1, 1], [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1), (2, 3, 1)], 2)

private theorem accepts : graphPartitioningUnitWeightsDec 4 (bitEncode completeFour) = true := by
  simp only [graphPartitioningUnitWeightsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed GraphPartitioning.WellFormed; decide, fun _ => 0, fun b => ?_,
    by decide⟩
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by decide)

private theorem rejects : graphPartitioningUnitWeightsDec 3 (bitEncode completeFour) = false := by
  simp only [graphPartitioningUnitWeightsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, c, hblock, hcut⟩
  have h := hblock (c 0)
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ] at h
  simp only [List.filter_cons, List.filter_nil] at hcut
  grind

-- Membership in NP, for the two bounds.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∃ w, w.length ≤ p.eval (bitEncode completeFour).length ∧
      R (bitEncode completeFour, w) = true := by
  obtain ⟨p, R, hR, h⟩ := (graphPartitioningUnitWeightsFixedK_npComplete 4 (by decide)).1
  exact ⟨p, R, hR, (h _).mp accepts⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ w, w.length ≤ p.eval (bitEncode completeFour).length →
      R (bitEncode completeFour, w) = false := by
  obtain ⟨p, R, hR, h⟩ := (graphPartitioningUnitWeightsFixedK_npComplete 3 le_rfl).1
  refine ⟨p, R, hR, fun w hw => Bool.eq_false_iff.mpr fun hv => ?_⟩
  exact Bool.eq_false_iff.mp rejects ((h _).mpr ⟨w, hw, hv⟩)

-- NP-hardness, applied to a problem in NP.
example : Cslib.Complexity.PolyManyOneRed PartitionIntoCliquesK4Free.partitionIntoCliquesK4FreeDec
    (graphPartitioningUnitWeightsDec 3) :=
  (graphPartitioningUnitWeightsFixedK_npComplete 3 le_rfl).2 _
    PartitionIntoCliquesK4Free.partitionIntoCliquesK4Free_mem_NP

-- The statement is NP-completeness as `Cslib.Complexity.NPComplete` bundles it.
example (K : ℕ) (hK : 3 ≤ K) : Cslib.Complexity.NPComplete (graphPartitioningUnitWeightsDec K) :=
  graphPartitioningUnitWeightsFixedK_npComplete K hK

end CSLibExtTest.Complexity.NPComplete.GraphPartitioningUnitWeightsFixedK
