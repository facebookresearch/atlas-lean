/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ProliferationTransport

/-!
# Tests for the proliferation-weighted optimal transport loss
-/

namespace DomainsTest.Biology.SystemsBiology.ProliferationTransport

open Domains.Biology.SystemsBiology.ProliferationTransport

-- Equal expected descendant numbers give uniform source weights.
example : prolifWeights (M := 3) (fun _ : Fin 2 => (⟨1, one_pos⟩ : {x : ℝ // 0 < x}))
    (Sum.inl 0) = 1 / 2 := by
  rw [prolifWeights_inl]
  norm_num

-- A cell with twice the descendants of the other carries twice the source weight.
example : prolifWeights (M := 1) (fun i : Fin 2 => if i = 0 then (⟨2, two_pos⟩ :
      {x : ℝ // 0 < x}) else ⟨1, one_pos⟩) (Sum.inl 0) = 2 / 3 := by
  rw [prolifWeights_inl]
  norm_num [Fin.sum_univ_two]

-- The source weights vanish at the targets and the target weights at the sources.
example (n : Fin 2 → {x : ℝ // 0 < x}) (j : Fin 3) :
    prolifWeights n (Sum.inr j) = 0 ∧ uniformTargetWeights 2 3 (Sum.inl 0) = 0 :=
  ⟨prolifWeights_inr n j, uniformTargetWeights_inl 2 3 0⟩

-- The target weights are uniform.
example (j : Fin 4) : uniformTargetWeights 2 4 (Sum.inr j) = 1 / 4 := by
  rw [uniformTargetWeights_inr]
  norm_num

-- No births and no deaths leave one expected descendant, and zero growth rate.
example (Δt : ℝ) : expectedDescendants 0 0 Δt = 1 ∧ growthRate 0 0 = 0 := by
  rw [expectedDescendants_def, growthRate_def]
  norm_num

-- The growth rate is the logarithm of the expected descendant number per unit time.
example (b d : ℝ) : growthRate b d = Real.log (expectedDescendants b d 2) / 2 :=
  growthRate_eq_log_expectedDescendants b d two_pos

-- A rectangular plan has nonnegative entries and the prescribed column sums.
example (n : Fin 2 → {x : ℝ // 0 < x}) (π : Fin 2 → Fin 3 → ℝ) (h : IsRectangularPlan n π) :
    (∀ i j, 0 ≤ π i j) ∧ ∀ j, ∑ i, π i j = (3 : ℝ)⁻¹ :=
  ⟨((isRectangularPlan_iff n π).1 h).1, ((isRectangularPlan_iff n π).1 h).2.2⟩

-- With no births and no deaths, the mean population size of the linear birth–death process
-- started from one cell stays one.
example :
    HasSum (fun m : ℕ => (m : ℝ) * MathlibExt.Probability.LinearBirthDeath.prob 0 0 1 m) 1 := by
  simpa [expectedDescendants_def] using
    expectedDescendants_eq_mean (b := 0) (d := 0) (Δt := 1) le_rfl le_rfl zero_le_one

end DomainsTest.Biology.SystemsBiology.ProliferationTransport
