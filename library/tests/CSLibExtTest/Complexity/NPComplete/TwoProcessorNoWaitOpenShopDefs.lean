/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopDefs
import Mathlib.Order.Interval.Set.Disjoint

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop

open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
  (IsOpenShopSchedule taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : OpenShopSchedulingInstance) :
    twoProcessorNoWaitOpenShopDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorNoWaitOpenShopFeasible i := by
  simp [twoProcessorNoWaitOpenShopDec, bitDecode_bitEncode]

/-- The two tasks of job `j` occupy disjoint intervals. -/
private theorem job_disjoint (i : OpenShopSchedulingInstance) (σ : Fin i.1 → Fin i.2.1.length → ℕ)
    (h : IsOpenShopSchedule i σ) (j : Fin i.2.1.length) (p q : Fin i.1) (hpq : p ≠ q) :
    min (σ p j + taskLength i p j) (σ q j + taskLength i q j) ≤ max (σ p j) (σ q j) :=
  Set.Ico_disjoint_Ico.mp (h.2.2.1 j p q hpq)

/-- `n` jobs of two unit tasks on two processors, deadline `D`. -/
private abbrev unit (n D : ℕ) : OpenShopSchedulingInstance := (2, List.replicate n [1, 1], D)

/-- One job runs on processor `0` at `0` and, without waiting, on processor `1` at `1`. -/
private theorem one_two : TwoProcessorNoWaitOpenShopFeasible (unit 1 2) := by
  refine ⟨fun p _ => p.1, ?_, by unfold taskLength; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- Two jobs fit by `2` with their tasks in opposite processor orders. -/
example : TwoProcessorNoWaitOpenShopFeasible (unit 2 2) := by
  refine ⟨fun p j => if p.1 = j.1 then 0 else 1, ?_, by unfold taskLength; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- A job's two unit tasks may not overlap, so they cannot both end by `1`. -/
private theorem one_one : ¬ TwoProcessorNoWaitOpenShopFeasible (unit 1 1) := by
  rintro ⟨σ, h, -⟩
  have d := job_disjoint _ σ h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have e0 := h.2.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩
  have e1 := h.2.2.2 ⟨1, by decide⟩ ⟨0, by decide⟩
  change min (σ _ _ + 1) (σ _ _ + 1) ≤ max (σ _ _) (σ _ _) at d
  change σ _ _ + 1 ≤ 1 at e0 e1
  omega

/-- The decision problem accepts the encoding of `unit 1 2`. -/
example : twoProcessorNoWaitOpenShopDec (bitEncode (unit 1 2)) = true := by
  have hw : WellFormed (unit 1 2) := by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide
  simp [twoProcessorNoWaitOpenShopDec, bitDecode_bitEncode, hw, one_two]

/-- It rejects the encoding of the well-formed instance `unit 1 1`. -/
example : WellFormed (unit 1 1) ∧ twoProcessorNoWaitOpenShopDec (bitEncode (unit 1 1)) = false := by
  refine ⟨by unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide, ?_⟩
  simp [twoProcessorNoWaitOpenShopDec, bitDecode_bitEncode, one_one]

/-- Malformed: three processors, though the job's tasks run back to back by `3`. -/
example : TwoProcessorNoWaitOpenShopFeasible ((3, [[1, 1, 1]], 3) : OpenShopSchedulingInstance) ∧
    ¬ WellFormed ((3, [[1, 1, 1]], 3) : OpenShopSchedulingInstance) := by
  refine ⟨⟨fun p _ => p.1, ?_, by unfold taskLength; decide⟩, by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorNoWaitOpenShopDec [true] = false := by
  have h : bitDecode (α := OpenShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorNoWaitOpenShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop
