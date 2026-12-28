/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianScaleChernoffTilt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Real

example (u v : NNReal) (hu : u ≠ 0) (hv : v ≠ 0) (ord : (u:ℝ)⁻¹ < (v:ℝ)⁻¹) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1,
      (∫ x : ℝ, (gaussianPDFReal 0 u x)^(1-s)*(gaussianPDFReal 0 v x)^s) < 1 := by
  have h := gaussian_scale_chernoff_tilt u v hu hv ord
  let s := (((v:ℝ)⁻¹-(u:ℝ)⁻¹)/(log (v:ℝ)⁻¹-log (u:ℝ)⁻¹)-(u:ℝ)⁻¹)/((v:ℝ)⁻¹-(u:ℝ)⁻¹)
  have hs : s ∈ Set.Ioo (0:ℝ) 1 := h.2.2.1
  have comp := h.2.2.2.2 0 (by norm_num)
  have lt := lt_of_le_of_ne comp.1 (fun eq => hs.1.ne' (comp.2.mp eq))
  refine ⟨s,hs,?_⟩; simpa [s,integral_gaussianPDFReal_eq_one _ hu] using lt
