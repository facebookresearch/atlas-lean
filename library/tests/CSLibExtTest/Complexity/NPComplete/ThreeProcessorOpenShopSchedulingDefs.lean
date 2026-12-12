/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorOpenShopSchedulingDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : OpenShopScheduling.OpenShopSchedulingInstance) :
    threeProcessorOpenShopSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ OpenShopScheduling.OpenShopSchedulingFeasible i := by
  simp [threeProcessorOpenShopSchedulingDec, bitDecode_bitEncode]

/-- Two half-open intervals are disjoint when one ends before the other starts. -/
private theorem ico_disjoint {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Set.Ico a b) (Set.Ico c d) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  simp only [Set.mem_Ico] at hx hy
  omega

/-- Two disjoint unit intervals start at different times. -/
private theorem ne_of_disjoint {a c : ℕ} (h : Disjoint (Set.Ico a (a + 1)) (Set.Ico c (c + 1))) :
    a ≠ c := fun hac => Set.disjoint_left.1 h ⟨le_refl a, by omega⟩ ⟨by omega, by omega⟩

open OpenShopScheduling (OpenShopSchedulingInstance OpenShopSchedulingFeasible)
open NoWaitFlowShopScheduling (taskLength)

/-- One job runs its three unit tasks at `0`, `1` and `2` and ends by `3`. -/
private theorem one_feasible : OpenShopSchedulingFeasible (3, [[1, 1, 1]], 3) := by
  refine ⟨![![0], ![1], ![2]], by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- The decision problem accepts the job with deadline `3`. -/
example : threeProcessorOpenShopSchedulingDec (bitEncode ((3, [[1, 1, 1]], 3) :
    OpenShopSchedulingInstance)) = true := by
  have hw : WellFormed ((3, [[1, 1, 1]], 3) : OpenShopSchedulingInstance) := by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide
  simp [threeProcessorOpenShopSchedulingDec, bitDecode_bitEncode, hw, one_feasible]

/-- By deadline `2` the three unit tasks of one job would start at `0` or `1`, so two of them
would share a start: the well-formed instance is rejected. -/
example : WellFormed ((3, [[1, 1, 1]], 2) : OpenShopSchedulingInstance) ∧
    threeProcessorOpenShopSchedulingDec (bitEncode ((3, [[1, 1, 1]], 2) :
      OpenShopSchedulingInstance)) = false := by
  have hf : ¬ OpenShopSchedulingFeasible (3, [[1, 1, 1]], 2) := by
    rintro ⟨σ, -, -, hdis, hD⟩
    have e0 := hD 0 0
    have e1 := hD 1 0
    have e2 := hD 2 0
    have d01 := hdis 0 0 1 (by decide)
    have d02 := hdis 0 0 2 (by decide)
    have d12 := hdis 0 1 2 (by decide)
    simp [taskLength] at e0 e1 e2 d01 d02 d12
    have := ne_of_disjoint d01
    have := ne_of_disjoint d02
    have := ne_of_disjoint d12
    omega
  exact ⟨by unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide,
    by simp [threeProcessorOpenShopSchedulingDec, bitDecode_bitEncode, hf]⟩

/-- Two processors do not meet the fixed three-processor restriction, although the general
problem accepts the instance. -/
example : OpenShopSchedulingFeasible (2, [[1, 1]], 2) ∧
    threeProcessorOpenShopSchedulingDec
      (bitEncode ((2, [[1, 1]], 2) : OpenShopSchedulingInstance)) = false := by
  refine ⟨⟨![![0], ![1]], by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩, ?_⟩
  · apply ico_disjoint
    fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]
  have h : ¬ WellFormed ((2, [[1, 1]], 2) : OpenShopSchedulingInstance) := fun h =>
    absurd h.2 (by decide)
  simp [threeProcessorOpenShopSchedulingDec, bitDecode_bitEncode, h]

/-- A job listing two tasks on three processors is malformed. -/
example : ¬ WellFormed ((3, [[1, 1]], 3) : OpenShopSchedulingInstance) := by
  unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorOpenShopSchedulingDec [true] = false := by
  have h : bitDecode (α := OpenShopScheduling.OpenShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorOpenShopSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling
