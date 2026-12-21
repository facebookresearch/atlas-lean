/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open SingleMachineChainsTimeLagMakespan (SingleMachineChainsTimeLagMakespanInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleMachineChainsTimeLagMakespanInstance) :
    singleMachineUnitChainsUnitLagWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i := by
  simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, bitDecode_bitEncode]

/-- Two jobs of weight `1` in the chain `0 → 1`, time lag `l`, and the bound `K`. -/
private abbrev chain (l K : ℕ) : SingleMachineChainsTimeLagMakespanInstance :=
  ([1, 1], [[0, 1]], l, K)

/-- The chain condition for the single chain `[0, 1]` of `chain l K`. -/
private theorem chain_lag (l K : ℕ) (S : ℕ → ℕ) (h : S 0 + 1 + l ≤ S 1) :
    ∀ c ∈ (chain l K).2.1, ∀ k, k + 1 < c.length →
      S (c.getD k 0) + 1 + (chain l K).2.2.1 ≤ S (c.getD (k + 1) 0) := by
  intro c hc k hk
  rcases List.mem_singleton.mp hc with rfl
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  exact h

/-- Unit jobs at `0` and `2` complete at `1` and `3`. -/
private theorem chain_four_feasible :
    SingleMachineUnitChainsUnitLagWeightedCompletionFeasible (chain 1 4) :=
  ⟨fun j => 2 * j, by unfold IsOneProcessorSchedule; decide, chain_lag 1 4 _ (by decide),
    by unfold weight; decide⟩

/-- Job `1` starts at least `2` after job `0`, so the weighted completion times sum to `4` or
more. -/
private theorem chain_three_infeasible :
    ¬ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible (chain 1 3) := by
  rintro ⟨S, -, hl, hs⟩
  have h01 : S 0 + 1 + 1 ≤ S 1 := hl [0, 1] (by simp) 0 (by decide)
  simp [Finset.sum_range_succ, weight] at hs
  omega

/-- The decision problem accepts the encoding of `chain 1 4`. -/
example : singleMachineUnitChainsUnitLagWeightedCompletionDec (bitEncode (chain 1 4)) = true := by
  have hw : WellFormed (chain 1 4) := by
    unfold WellFormed SingleMachineChainsTimeLagMakespan.WellFormed; decide
  simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, bitDecode_bitEncode, hw,
    chain_four_feasible]

/-- It rejects the encoding of the well-formed instance `chain 1 3`. -/
example : WellFormed (chain 1 3) ∧
    singleMachineUnitChainsUnitLagWeightedCompletionDec (bitEncode (chain 1 3)) = false := by
  refine ⟨by unfold WellFormed SingleMachineChainsTimeLagMakespan.WellFormed; decide, ?_⟩
  simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, bitDecode_bitEncode,
    chain_three_infeasible]

/-- Malformed: time lag `2`. The feasibility predicate alone accepts the instance with jobs at
`0` and `3`. -/
example : SingleMachineUnitChainsUnitLagWeightedCompletionFeasible (chain 2 5) ∧
    ¬ WellFormed (chain 2 5) ∧
    singleMachineUnitChainsUnitLagWeightedCompletionDec (bitEncode (chain 2 5)) = false := by
  have hw : ¬ WellFormed (chain 2 5) := by
    unfold WellFormed SingleMachineChainsTimeLagMakespan.WellFormed; decide
  refine ⟨⟨fun j => 3 * j, by unfold IsOneProcessorSchedule; decide,
    chain_lag 2 5 _ (by decide), by unfold weight; decide⟩, hw, ?_⟩
  simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: job `0` occurs twice in the chains. -/
example : ¬ WellFormed (([1, 1], [[0, 0]], 1, 9) : SingleMachineChainsTimeLagMakespanInstance) := by
  unfold WellFormed SingleMachineChainsTimeLagMakespan.WellFormed; decide

/-- The weights are the first component, read with `getD`. -/
example : weight (chain 1 4) 1 = 1 ∧ weight (chain 1 4) 7 = 0 := by unfold weight; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleMachineUnitChainsUnitLagWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := SingleMachineChainsTimeLagMakespanInstance) [true] = none := rfl
  simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion
