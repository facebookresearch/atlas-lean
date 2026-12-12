/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance) :
    multipurposeParallelTwoMachinesWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i := by
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode]

open MultipurposeParallelTwoMachinesWeightedCompletion (weight)

/-- The operation of the one-operation job `j`. -/
private abbrev op (i : MPMJobShopInstance) (j : Fin i.2.1.length)
    (h : 0 < (i.2.1.get j).length) : Operation i :=
  ⟨j, ⟨0, h⟩⟩

/-- Two unit operations that may only use machine `1` do not overlap in an MPM schedule. -/
private theorem shared_machine (i : MPMJobShopInstance) (a σ : Operation i → ℕ)
    (h : IsMPMJobShopSchedule i a σ) (t t' : Operation i) (hne : t ≠ t')
    (ht : MultiPurposeJobShopThreeJobs.eligible i t = [1])
    (ht' : MultiPurposeJobShopThreeJobs.eligible i t' = [1])
    (lt : opLength i t = 1) (lt' : opLength i t' = 1) :
    σ t + 1 ≤ σ t' ∨ σ t' + 1 ≤ σ t := by
  have ma := h.1 t
  have mb := h.1 t'
  rw [ht, List.mem_singleton] at ma
  rw [ht', List.mem_singleton] at mb
  have := h.2.1 t t' hne (ma.trans mb.symm) (by omega) (by omega)
  rwa [lt, lt'] at this

/-- `m` machines, two one-operation jobs that both need machine `1`, unit weights, bound
`K`. -/
private abbrev clash (m K : ℕ) : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
  ((m, [[(1, [1])], [(1, [1])]], K), [1, 1])

/-- Run back to back on machine `1`, the jobs complete at `1` and `2`: total `3`. -/
private theorem clash_three :
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible (clash 2 3) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold weight opLength; decide⟩

/-- The two jobs cannot both complete at `1`, so the total is at least `3`. -/
private theorem clash_two :
    ¬ MultipurposeParallelTwoMachinesWeightedCompletionFeasible (clash 2 2) := by
  rintro ⟨a, σ, h, hK⟩
  have := shared_machine _ a σ h (op _ ⟨0, by decide⟩ (by decide)) (op _ ⟨1, by decide⟩ (by decide))
    (by decide) rfl rfl rfl rfl
  have hs := Finset.sum_le_sum_of_subset
    (f := fun t : Operation (clash 2 2).1 => weight (clash 2 2) t.1 * (σ t + opLength _ t))
    (Finset.subset_univ {op _ ⟨0, by decide⟩ (by decide), op _ ⟨1, by decide⟩ (by decide)})
  rw [Finset.sum_pair (by decide)] at hs
  change 1 * (σ _ + 1) + 1 * (σ _ + 1) ≤ _ at hs
  change _ ≤ 2 at hK
  omega

/-- On different machines both jobs complete at `1`: total `2`. -/
private theorem split_two : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
    ((2, [[(1, [1])], [(1, [2])]], 2), [1, 1]) :=
  ⟨fun t => t.1 + 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold weight opLength; decide⟩

/-- The decision problem accepts the jobs on different machines with bound `2`. -/
example : multipurposeParallelTwoMachinesWeightedCompletionDec
    (bitEncode (((2, [[(1, [1])], [(1, [2])]], 2), [1, 1]) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance)) = true := by
  have hw : WellFormed (((2, [[(1, [1])], [(1, [2])]], 2), [1, 1]) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hw, split_two]

/-- It accepts the clashing jobs with bound `3` and rejects them with bound `2`. -/
example : multipurposeParallelTwoMachinesWeightedCompletionDec (bitEncode (clash 2 3)) = true ∧
    WellFormed (clash 2 2) ∧
    multipurposeParallelTwoMachinesWeightedCompletionDec (bitEncode (clash 2 2)) = false := by
  have hw3 : WellFormed (clash 2 3) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  have hw2 : WellFormed (clash 2 2) := by
    unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide
  refine ⟨?_, hw2, ?_⟩
  · simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, hw3,
      clash_three]
  · simp [multipurposeParallelTwoMachinesWeightedCompletionDec, bitDecode_bitEncode, clash_two]

/-- A missing weight reads as `0`. -/
example : weight (((2, [[(1, [1])]], 0), []) :
    MultipurposeParallelTwoMachinesWeightedCompletionInstance) ⟨0, by decide⟩ = 0 := rfl

/-- Malformed: no weight listed, though the weightless instance meets the bound `0`. -/
example : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
      (((2, [[(1, [1])]], 0), []) : MultipurposeParallelTwoMachinesWeightedCompletionInstance) ∧
    ¬ WellFormed (((2, [[(1, [1])]], 0), []) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance) :=
  ⟨⟨fun _ => 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold weight opLength; decide⟩,
    by unfold WellFormed MultipurposeParallelTwoMachinesMakespan.WellFormed MPMWellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) [true] =
      none := rfl
  simp [multipurposeParallelTwoMachinesWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
