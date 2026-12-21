/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Probability.HalfMassHittingTimeMixing

/-!
# Tests for half-mass hitting times

A chain started inside the target has zero hitting time. On two states, survival for one step
outside a singleton target is exactly the probability of staying in the other state.
-/

open MathlibExt.Probability.HalfMassHittingTimeMixingAIMConvexGeometryProblem28Wanted

example {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) {x : Fin n} (hx : x ∈ A) :
    expectedHittingTime P A x = 0 := by
  simp [expectedHittingTime, notYetHit, hx]

example (P : Matrix (Fin 2) (Fin 2) ℝ) : notYetHit P {0} 1 1 = P 1 1 := by
  simp [notYetHit, killedOn, Fin.sum_univ_two]

-- A set of mass exactly one half contributes even if the chain is not stochastic.
example (P : Matrix (Fin 2) (Fin 2) ℝ) :
    1 ≤ halfMassHittingTime P (fun _ => 1 / 2) := by
  let A : Finset (Fin 2) := {0}
  have hA : (1 : ℝ) / 2 ≤ ∑ _y ∈ A, (1 : ℝ) / 2 := by simp [A]
  calc 1 = ∑ t ∈ ({0} : Finset ℕ), ENNReal.ofReal (notYetHit P A 1 t) := by
             simp [A, notYetHit, Fin.sum_univ_two]
    _ ≤ expectedHittingTime P A 1 := sum_le_tsum _
    _ ≤ halfMassHittingTime P (fun _ => 1 / 2) :=
      le_iSup_of_le (1 : Fin 2) (le_iSup_of_le A (le_iSup_of_le hA le_rfl))

example : mixingTimeLeHalfMassHittingTime := mixingTimeLeHalfMassHittingTime_holds
