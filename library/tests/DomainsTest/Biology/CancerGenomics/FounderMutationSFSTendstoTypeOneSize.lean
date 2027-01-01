/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.FounderMutationSFSTendstoTypeOneSize
import DomainsTest.Biology.CancerGenomics.FounderMutationSFS
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for the limit of the type-1 population in the two-type tumour model

Instances of `tendsto_typeOneSize` at concrete rates, without and with death of type-1 cells, and
the independence of the limit law from the mutation rate.
-/

open MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction
open Domains.Biology.CancerGenomics.FounderMutationSFS
open DomainsTest.Biology.CancerGenomics.FounderMutationSFS
open WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

namespace DomainsTest.Biology.CancerGenomics.FounderMutationSFSTendstoTypeOneSize

/-- With `λ₀ = 1 / 2`, `λ₁ = 1` (no death), `u₁ = 1 / 4` and `V₀ = 4 / √π` one has `s_{1/2} = 0`
and `c_α V₀ = 1`, so `e^{-t} Z₁*(t)` converges in distribution to the sum of the points
`Γ_{j+1}^{-2}`. -/
example (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ p, g (exp (-t) * typeOneSize (1 / 2) 1 (1 / 4) (4 / √π) t p) ∂twoTypeLaw)
      atTop (𝓝 (∫ e, g (founderSum 1 (1 / 2) e) ∂arrivalLaw)) := by
  have h := tendsto_typeOneSize (l₀ := 1 / 2) (l₁ := 1) (u₁ := 1 / 4) (V₀ := 4 / √π) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by positivity) g
  have hs : medianSuccessTime (1 / 2) 1 (1 / 4) = 0 := by norm_num [medianSuccessTime]
  have hc : founderTailConst (1 / 2) 1 * (4 / √π) = 1 := by
    rw [founderTailConst_half]
    field_simp
  simpa only [hs, hc, one_mul, sub_zero, div_one] using h

/-- With `λ₀ = 1 / 4`, `λ₁ = 1 / 2` (death rate `1 / 2`), `u₁ = 1 / 8` and `V₀ = 1` the founding
time is again `0` and `c_α = √2 √π / 8`. -/
example (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ p, g (exp (-(1 / 2 * t)) * typeOneSize (1 / 4) (1 / 2) (1 / 8) 1 t p)
      ∂twoTypeLaw) atTop (𝓝 (∫ e, g (founderSum (√2 * √π / 8) (1 / 2) e) ∂arrivalLaw)) := by
  have h := tendsto_typeOneSize (l₀ := 1 / 4) (l₁ := 1 / 2) (u₁ := 1 / 8) (V₀ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos g
  have hα : (1 / 4 : ℝ) / (1 / 2) = 1 / 2 := by norm_num
  have hs : medianSuccessTime (1 / 4) (1 / 2) (1 / 8) = 0 := by norm_num [medianSuccessTime]
  have hc : founderTailConst (1 / 4) (1 / 2) * 1 = √2 * √π / 8 := by
    have h2 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = √2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]
    rw [founderTailConst, hα, h2, Real.Gamma_one_half_eq]
    ring
  simpa only [hs, hc, hα, sub_zero] using h

/-- The limit law does not depend on the mutation rate: at two rates `u` and `v` the expectations
of a bounded continuous function have the same limit. -/
example {l₀ l₁ u v V₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hl₁ : l₁ ≤ 1) (hu : 0 < u) (hv : 0 < v)
    (hV₀ : 0 < V₀) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t =>
      ∫ p, g (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u))) * typeOneSize l₀ l₁ u V₀ t p)
          ∂twoTypeLaw -
        ∫ p, g (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ v))) * typeOneSize l₀ l₁ v V₀ t p)
          ∂twoTypeLaw) atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_typeOneSize hl₀ hl hl₁ hu hV₀ g).sub (tendsto_typeOneSize hl₀ hl hl₁ hv hV₀ g)

end DomainsTest.Biology.CancerGenomics.FounderMutationSFSTendstoTypeOneSize
