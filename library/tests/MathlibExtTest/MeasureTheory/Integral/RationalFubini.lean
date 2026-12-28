/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.RationalFubini

open Set MeasureTheory Filter

local notation "K" => (fun x y : ℝ ↦ (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "μ" => (volume.restrict I)

-- The rightmost vertical slice has integral one half.
example : (∫ y in I, K 1 y) = 1 / 2 := by
  convert Real.integral_Icc_rational_fubini_section one_ne_zero zero_le_one using 1
  norm_num

-- The general section formula also includes an interval of zero length.
example : (∫ y in Icc 0 0, K (-2) y) = 0 := by
  convert Real.integral_Icc_rational_fubini_section (x := -2) (b := 0) (by norm_num) le_rfl using 1
  norm_num

-- Both orders occur in the claimed strict inequality.
example : (∫ y in I, ∫ x in I, K x y) < (∫ x in I, ∫ y in I, K x y) := by
  obtain ⟨hv, hh⟩ := Real.iterated_integrals_rational_fubini
  rw [hh, hv]
  linarith [Real.pi_pos]

-- Nonintegrability is with respect to planar Lebesgue measure restricted to the square.
example : ¬IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (I ×ˢ I) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Real.rational_fubini_not_integrable_not_nonneg_ae.1

-- Tonelli's nonnegativity hypothesis fails on more than a null set.
example : ∃ᵐ p : ℝ × ℝ ∂(μ).prod μ, K p.1 p.2 < 0 := by
  change ¬∀ᵐ p : ℝ × ℝ ∂(μ).prod μ, ¬K p.1 p.2 < 0
  simpa only [not_lt] using Real.rational_fubini_not_integrable_not_nonneg_ae.2
