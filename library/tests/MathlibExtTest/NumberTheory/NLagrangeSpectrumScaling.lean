/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumScaling
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- Scaling a classical Lagrange value by 3 lands in the 3-Lagrange spectrum, and then, through
-- the divisibility inclusion, back in the classical spectrum.
example (α : ℝ) (hα : α ∈ nLagrangeSpectrum 1) :
    3 * α ∈ nLagrangeSpectrum 3 ∧ 3 * α ∈ nLagrangeSpectrum 1 := by
  have h : (3 : ℝ) * α ∈ nLagrangeSpectrum 3 := by
    simpa using (smul_spectrum_subset_nSpectrum 3 (by norm_num)).1 ⟨α, hα, rfl⟩
  exact ⟨h, (nSpectrum_subset_of_dvd 1 3 le_rfl (one_dvd 3) (by norm_num)).2.1 h⟩

-- The same for the Markoff spectra at index 4.
example (α : ℝ) (hα : α ∈ nMarkoffSpectrum 1) :
    4 * α ∈ nMarkoffSpectrum 4 ∧ 4 * α ∈ nMarkoffSpectrum 2 := by
  have h : (4 : ℝ) * α ∈ nMarkoffSpectrum 4 := by
    simpa using (smul_spectrum_subset_nSpectrum 4 (by norm_num)).2 ⟨α, hα, rfl⟩
  exact ⟨h, (nSpectrum_subset_of_dvd 2 4 (by norm_num) (by norm_num) (by norm_num)).1.2 h⟩

-- A classical value attained at an irrational number is, scaled by 5, a 5-Lagrange value.
example (ξ : ℝ) (hξ : Irrational ξ) :
    ∃ ζ : ℝ, Irrational ζ ∧ nLagrangeApproximability 5 ζ = 5 * nLagrangeApproximability 1 ξ := by
  simpa using exists_nLagrangeApproximability_eq_mul hξ (n := 5) (by norm_num)

-- The pair version keeps the two points distinct.
example (ξ ξ' : ℝ) (hξ : Irrational ξ) (hξ' : Irrational ξ') (hne : ξ ≠ ξ') :
    ∃ ζ ζ' : ℝ, Irrational ζ ∧ Irrational ζ' ∧ ζ ≠ ζ' ∧
      nMarkoffApproximability 6 ζ ζ' = 6 * nMarkoffApproximability 1 ξ ξ' := by
  simpa using exists_nMarkoffApproximability_eq_mul hξ hξ' hne (n := 6) (by norm_num)

-- Halving the input at most doubles the classical values; no irrationality is needed.
example (x x' : ℝ) :
    nLagrangeApproximability 1 (x / 2) ≤ 2 * nLagrangeApproximability 1 x ∧
      nMarkoffApproximability 1 (x / 2) (x' / 2) ≤ 2 * nMarkoffApproximability 1 x x' := by
  simpa using
    And.intro (nLagrangeApproximability_one_div_le x (m := 2) (by norm_num))
      (nMarkoffApproximability_one_div_le x x' (m := 2) (by norm_num))

-- The Markoff value is invariant under the translation `x ↦ x + 1` applied to both points.
example (x x' : ℝ) :
    nMarkoffApproximability 1 (x + 1) (x' + 1) = nMarkoffApproximability 1 x x' := by
  simpa using nMarkoffApproximability_one_unimodular (x := x) (x' := x') 1 1 0 1 (by norm_num)
    (by norm_num) (by norm_num)

-- The inversion `x ↦ 1 / x`, of determinant `-1`, preserves the Markoff value of nonzero points.
example (x x' : ℝ) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    nMarkoffApproximability 1 (1 / x) (1 / x') = nMarkoffApproximability 1 x x' := by
  simpa using nMarkoffApproximability_one_unimodular (x := x) (x' := x') 0 1 1 0 (by norm_num)
    (by simpa using hx) (by simpa using hx')
