/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.LeibnizCounterexample

open LeibnizCounterexample BoxIntegral

local notation "B₁" => (Box.mk (ι := Fin 1) 0 1 (fun _ => zero_lt_one))
local notation "G" => (fun y : ℝ => BoxIntegral.integral B₁ IntegrationParams.Riemann
  (fun x => cubicParameterKernel (x 0) y) BoxAdditiveMap.volume)

-- The assigned value at the origin and a nonzero section value can both be observed.
example : cubicParameterKernel 0 0 = 0 ∧ cubicParameterKernel 1 1 = 1 / 4 := by
  norm_num [cubicParameterKernel]

-- A negative parameter gives a negative integral; this is a tagged Riemann value.
example : HasIntegral B₁ IntegrationParams.Riemann (fun x => cubicParameterKernel (x 0) (-1))
    BoxAdditiveMap.volume (-(1 / 4)) := by
  have h := hasIntegral_section (-1)
  norm_num at h ⊢; exact h

example : ContinuousAt (deriv G) 0 ∧ HasDerivAt G 0 1 :=
  ⟨derivative_of_integrated_sections.1.continuousAt, by
    simpa using derivative_of_integrated_sections.2 1⟩

-- These are genuine parameter derivatives, including at the singular corner.
example : HasDerivAt (cubicParameterKernel 0) 0 0 ∧ HasDerivAt (cubicParameterKernel 1) (1 / 4) 1 := by
  constructor
  · simpa using hasDerivAt_parameter 0 0
  · have h := hasDerivAt_parameter 1 1; norm_num at h ⊢; exact h

-- The discrepancy is nonzero even though the differentiated section is integrable.
example : BoxIntegral.Integrable B₁ IntegrationParams.Riemann
    (fun x => deriv (cubicParameterKernel (x 0)) 0) BoxAdditiveMap.volume ∧
    deriv G 0 - BoxIntegral.integral B₁ IntegrationParams.Riemann
      (fun x => deriv (cubicParameterKernel (x 0)) 0) BoxAdditiveMap.volume = 1 / 2 := by
  obtain ⟨hi, hg, hj, -⟩ := failure_at_zero
  exact ⟨hi 0, by rw [hg, hj, sub_zero]⟩

example (h : BoxIntegral.integral B₁ IntegrationParams.Riemann
    (fun x => deriv (cubicParameterKernel (x 0)) 0) BoxAdditiveMap.volume = deriv G 0) : False :=
  failure_at_zero.2.2.2 h.symm
