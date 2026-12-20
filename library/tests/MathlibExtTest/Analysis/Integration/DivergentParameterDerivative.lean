/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DivergentParameterDerivative

open DivergentParameterDerivative BoxIntegral Filter Real
open scoped Topology

local notation "B₁" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))

-- The function is zero on both axes, but its y derivative need not be zero on the x-axis.
example : oscillatingKernel 0 0 = 0 ∧ oscillatingKernel 2 0 = 0 := by simp [oscillatingKernel]

example : ContinuousAt (Function.uncurry oscillatingKernel) (0, 0) ∧
    BoxIntegral.Integrable B₁ IntegrationParams.Riemann (fun x => oscillatingKernel (x 0) 0)
      BoxAdditiveMap.volume :=
  ⟨continuous_and_integrable_sections.1.continuousAt, continuous_and_integrable_sections.2 0⟩

example : HasDerivAt (oscillatingKernel 0) 0 0 ∧ HasDerivAt (oscillatingKernel 2) (1/2) 0 := by
  constructor
  · simpa using hasDerivAt_parameter 0 0
  · have h := hasDerivAt_parameter 2 0; norm_num at h ⊢; exact h

-- Following this specific line detects the failure of joint continuity at the corner.
example (hc : ContinuousAt (fun p : ℝ × ℝ => deriv (oscillatingKernel p.1) p.2) (0, 0)) : False :=
  parameter_derivative_discontinuous.1 hc

example : Tendsto (fun n : ℕ => deriv (oscillatingKernel (1 / ((n : ℝ) + 1))) 0) atTop atTop := by
  apply parameter_derivative_discontinuous.2.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩

-- A positive cutoff has a finite value; the full improper integral cannot have value zero.
example : (∫ x in (1/2 : ℝ)..1, deriv (oscillatingKernel x) 0) = log 2 := by
  rw [improper_integral_diverges.1 _ (by norm_num), one_div, Real.log_inv, neg_neg]

example (h : Tendsto (fun a : ℝ => ∫ x in a..1, deriv (oscillatingKernel x) 0)
    (𝓝[>] 0) (𝓝 0)) : False := improper_integral_diverges.2.2 ⟨0, h⟩
