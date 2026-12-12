/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.LinearizedCalcium

/-! # Tests of the linearized time-fractional calcium model: the constant steady state -/

namespace DomainsTest.Biology.Neuroscience.LinearizedCalcium

open MetaMathlibExt Domains.Biology.Neuroscience.LinearizedCalcium

/-- The constant `C ≡ b / a` with initial data `g ≡ b / a` solves the model for every admissible
order and coefficients. -/
theorem isLinearizedCalciumSolution_const {u D a b : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 ≤ b) :
    IsLinearizedCalciumSolution u D a b (fun _ => b / a) (fun _ _ => b / a) := by
  refine ⟨hu, hu1, hD, ha, hb, fun _ => continuousOn_const, fun _ => rfl,
    fun x t ht => ⟨differentiableAt_const _, by simp, ?_⟩⟩
  have hv : D * deriv (deriv (fun _ : ℝ => b / a)) x - a * (b / a) + b = 0 := by
    simp [mul_div_cancel₀ b ha.ne']
  rw [hv]
  refine ⟨ht, ?_⟩
  split_ifs with h
  · exact hasDerivAt_const t _
  · exact ⟨hu, lt_of_le_of_ne hu1 h, differentiableOn_const _, by simp, by simp⟩

end DomainsTest.Biology.Neuroscience.LinearizedCalcium
