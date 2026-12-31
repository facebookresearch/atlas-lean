/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.Theis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scaling and signs in the Theis solution

Two examples of the effect of changing the pumping parameters.

## i. Overview

The first well has distinct pumping rate, storage and transmissivity. The second
has unit drawdown coefficient, so its logarithmic approximation can be checked
directly against the dimensionless error bound.

## ii. Key results

The examples check the radial flux at a finite radius, invariance under a change
of length and time, the sign of the logarithmic error and the normalization of
an arbitrary admissible similarity profile.

## iii. Table of contents

- A. Pumping and similarity
- B. The logarithmic approximation
- C. Normalized uniqueness

## iv. References

- `PhyslibExt.EarthScience.Theis`
-/

open Filter Set Topology PhyslibExt.EarthScience.Theis
open WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted

/-! ## A. Pumping and similarity -/

example : 2 * Real.pi * 2 * 4 * radialDeriv (theisDrawdown 5 3 2) 4 6 =
    -5 * Real.exp (-1) := by
  rw [radial_flux 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [theisVariable]

example : theisDrawdown 5 3 2 4 6 = theisDrawdown 5 3 2 8 24 := by
  norm_num [theisDrawdown, theisVariable]

/-! ## B. The logarithmic approximation -/

example :
    let s := theisDrawdown (4 * Real.pi) 1 1 1 25
    let a := Real.log 100 - Real.eulerMascheroniConstant
    0 < s - a ∧ s - a < 1 / 100 := by
  have hc : 0 < 4 * Real.pi := by positivity
  have hu : theisVariable 1 1 1 25 = (100 : ℝ)⁻¹ := by norm_num [theisVariable]
  have h := wellFunction_log_error (u := (100 : ℝ)⁻¹) (by norm_num)
  have heq : -Real.eulerMascheroniConstant - Real.log (100 : ℝ)⁻¹ =
      Real.log 100 - Real.eulerMascheroniConstant := by
    rw [Real.log_inv, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rw [heq] at h
  simpa only [theisDrawdown, mul_one, div_self hc.ne', one_mul, hu, one_div] using h

/-! ## C. Normalized uniqueness -/

example (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Ioi 0)) (hdecay : Tendsto F atTop (𝓝 0))
    (heq : IsRadialAquiferSolution 4 1 (fun r t => F (theisVariable 4 1 r t)))
    (hflux : ∀ t : ℝ, 0 < t →
      Tendsto (fun r => 2 * Real.pi * 1 * r *
          radialDeriv (fun ρ τ => F (theisVariable 4 1 ρ τ)) r t)
        (𝓝[>] 0) (𝓝 (-(4 * Real.pi)))) :
    ∀ u : ℝ, 0 < u → F u = wellFunction u := by
  have hc : 0 < 4 * Real.pi := by positivity
  have h := (theis_confined_aquifer_similarity_solution 1 4 (4 * Real.pi)
    (by norm_num) (by norm_num) hc).2.1 F hF hdecay heq hflux
  simpa only [mul_one, div_self hc.ne', one_mul] using h
