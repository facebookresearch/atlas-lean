/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletionRobotFlowShopThreeMachinesUnitReleaseCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin

namespace CSLibExtTest.Complexity.NPComplete
namespace
 RobotFlowShopThreeMachinesUnitReleaseCompletionRobotFlowShopThreeMachinesUnitReleaseCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance IsRobotSchedule)

private abbrev instanceWith (w K : ℕ) : RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  ([(2, 1, 3, w), (0, 2, 4, 1)], K)

private def starts (u v : ℕ) (j : Fin 2) : ℕ := if j = 0 then u else v

-- Both jobs have positive release dates; the second has a zero-length first transport.
private theorem scheduled :
    RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible (instanceWith 1 20) := by
  refine ⟨starts 3 4, starts 4 5, starts 6 5, starts 7 8, starts 8 10, ?_, ?_, ?_⟩
  · unfold IsRobotSchedule Function.Injective
    decide
  · decide
  · decide

private theorem smallBound :
    ¬ RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible (instanceWith 1 17) := by
  rintro ⟨a, b, c, e, f, ⟨order, -⟩, release, budget⟩
  have h₀ := order 0
  have h₁ := order 1
  have hr₀ : 3 ≤ a 0 := release 0
  have hr₁ : 4 ≤ a 1 := release 1
  change a 0 + 1 ≤ b 0 ∧ b 0 + 2 ≤ c 0 ∧ c 0 + 1 ≤ e 0 ∧ e 0 + 1 ≤ f 0 at h₀
  change a 1 + 1 ≤ b 1 ∧ b 1 + 0 ≤ c 1 ∧ c 1 + 1 ≤ e 1 ∧ e 1 + 2 ≤ f 1 at h₁
  change (∑ j : Fin 2, ((instanceWith 1 17).1.get j).2.2.2 * (f j + 1)) ≤ 17 at budget
  rw [Fin.sum_univ_two] at budget
  change 1 * (f 0 + 1) + 1 * (f 1 + 1) ≤ 17 at budget
  omega

-- The NP verifier has a bounded accepting certificate for the feasible input and rejects every
-- bounded certificate for the low budget, nonunit weight, and truncated encoding.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode (instanceWith 1 20)).length ∧
      v (bitEncode (instanceWith 1 20), w) = true) ∧
    ∀ x ∈ [bitEncode (instanceWith 1 17), bitEncode (instanceWith 2 30), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → v (x, w) = false := by
  obtain ⟨p, v, hp, hv⟩ := robotFlowShopThreeMachinesUnitReleaseCompletion_mem_NP
  refine ⟨p, v, hp, (hv _).mp ?_, ?_⟩
  · have hw : WellFormed (instanceWith 1 20) := by unfold WellFormed; decide
    simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, scheduled, hw]
  · intro x hx w hw
    have deny : robotFlowShopThreeMachinesUnitReleaseCompletionDec x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, smallBound]
      · have h : ¬WellFormed (instanceWith 2 30) := by unfold WellFormed; decide
        simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, h]
      · have h : bitDecode (α := RobotFlowShopThreeMachinesWeightedTardinessInstance)
            [true] = none := rfl
        simp [robotFlowShopThreeMachinesUnitReleaseCompletionDec, h]
    cases h : v (x, w)
    · rfl
    · have accept := (hv x).mpr ⟨w, hw, h⟩
      simp [deny] at accept

end
 RobotFlowShopThreeMachinesUnitReleaseCompletionRobotFlowShopThreeMachinesUnitReleaseCompletionMemNP
end CSLibExtTest.Complexity.NPComplete
