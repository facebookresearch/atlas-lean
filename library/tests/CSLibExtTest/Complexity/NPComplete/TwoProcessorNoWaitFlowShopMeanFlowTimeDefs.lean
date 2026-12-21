/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Disjoint

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime

open NoWaitFlowShopScheduling (IsFlowShopSchedule IsOpenShopSchedule taskLength)
open NoWaitFlowShopMeanFlowTime (NoWaitFlowShopMeanFlowTimeFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) :
    twoProcessorNoWaitFlowShopMeanFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ NoWaitFlowShopMeanFlowTime.NoWaitFlowShopMeanFlowTimeFeasible i := by
  simp [twoProcessorNoWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode]

/-- `n` jobs of two unit tasks on two processors, flow-time bound `K`. -/
private abbrev unit (n K : ℕ) : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance :=
  (2, List.replicate n [1, 1], K)

/-- One job runs on `[0, 1)` and, without waiting, on `[1, 2)`. -/
private theorem one_two : NoWaitFlowShopMeanFlowTimeFeasible (unit 1 2) := by
  refine ⟨fun p _ => p.1, ?_, by unfold taskLength; decide, by unfold taskLength; decide⟩
  simp only [IsFlowShopSchedule, IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- Two jobs one step apart complete on processor `1` at `2` and `3`: total `5`. -/
private theorem two_five : NoWaitFlowShopMeanFlowTimeFeasible (unit 2 5) := by
  refine ⟨fun p j => j.1 + p.1, ?_, by unfold taskLength; decide, by unfold taskLength; decide⟩
  simp only [IsFlowShopSchedule, IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- Both jobs complete on processor `1` at `2` or later and at different times, so the total is
at least `5`. -/
private theorem two_four : ¬ NoWaitFlowShopMeanFlowTimeFeasible (unit 2 4) := by
  rintro ⟨σ, ⟨⟨hinj, -, -, -⟩, hord⟩, -, hK⟩
  have o0 := hord ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have o1 := hord ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have hne : σ ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ σ ⟨1, by decide⟩ ⟨1, by decide⟩ :=
    fun h => absurd (hinj _ h) (by decide)
  have s := hK ⟨1, by decide⟩ rfl
  change σ _ _ + 1 ≤ σ _ _ at o0 o1
  change ∑ j : Fin 2, (σ ⟨1, by decide⟩ j + 1) ≤ 4 at s
  rw [Fin.sum_univ_two] at s
  change σ ⟨1, by decide⟩ ⟨0, by decide⟩ + 1 + (σ ⟨1, by decide⟩ ⟨1, by decide⟩ + 1) ≤ 4 at s
  omega

/-- The decision problem accepts `unit 1 2` and `unit 2 5`. -/
example : twoProcessorNoWaitFlowShopMeanFlowTimeDec (bitEncode (unit 1 2)) = true ∧
    twoProcessorNoWaitFlowShopMeanFlowTimeDec (bitEncode (unit 2 5)) = true := by
  have hw : WellFormed (unit 1 2) := by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide
  have hw' : WellFormed (unit 2 5) := by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide
  exact ⟨by simp [twoProcessorNoWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode, hw, one_two],
    by simp [twoProcessorNoWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode, hw', two_five]⟩

/-- It rejects the encoding of the well-formed instance `unit 2 4`. -/
example : WellFormed (unit 2 4) ∧
    twoProcessorNoWaitFlowShopMeanFlowTimeDec (bitEncode (unit 2 4)) = false := by
  refine ⟨by unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide, ?_⟩
  simp [twoProcessorNoWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode, two_four]

/-- Malformed: one processor, though the one-task job completes at `1`. -/
example : NoWaitFlowShopMeanFlowTimeFeasible ((1, [[1]], 1) :
      NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) ∧
    ¬ WellFormed ((1, [[1]], 1) : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) := by
  refine ⟨⟨fun _ _ => 0, ?_, by unfold taskLength; decide, by unfold taskLength; decide⟩,
    by unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide⟩
  simp only [IsFlowShopSchedule, IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorNoWaitFlowShopMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) [true] =
      none := rfl
  simp [twoProcessorNoWaitFlowShopMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime
