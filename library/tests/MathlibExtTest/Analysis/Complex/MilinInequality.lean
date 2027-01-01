/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.MilinInequality.Bounded
import MathlibExt.Analysis.Complex.MilinInequality.Weights
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Tests for `MathlibExt.Analysis.Complex.MilinInequality` -/

open MathlibExt.Analysis.Complex.MilinInequality
open Filter Topology Metric

namespace MathlibExtTest.MilinInequality

-- Test section: Milin weights. For `N = 1` the weight and its rate are both `exp (-t)`.
example : IsMilinWeights 1 (fun k t ↦ if k = 1 then Real.exp (-t) else 0)
    (fun k t ↦ if k = 1 then Real.exp (-t) else 0) where
  contDiffOn k := by split_ifs <;> fun_prop
  rate_nonneg k t _ := by split_ifs <;> positivity
  weight_nonneg k t _ := by split_ifs <;> positivity
  hasDerivAt k hk t _ := by
    obtain rfl : k = 1 := by simpa using hk
    simpa using (hasDerivAt_neg t).exp
  sub_eq k hk t _ := by
    obtain rfl : k = 1 := by simpa using hk
    simp
  weight_top t := by simp
  rate_top t := by simp
  tendsto k hk := by
    obtain rfl : k = 1 := by simpa using hk
    have h : Continuous fun t : ℝ ↦ Real.exp (-t) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

-- The initial values are part of the definition: the zero functions are not Milin weights for `1`.
example : ¬ IsMilinWeights 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) := fun h ↦ by
  have := tendsto_nhds_unique (h.tendsto 1 (by simp)) tendsto_const_nhds
  norm_num at this

example : ∃ τ a : ℕ → ℝ → ℝ, IsMilinWeights 5 τ a := exists_isMilinWeights 5

-- Test section: univalent self-maps. Dilations by `a ≤ 1` are examples.
private theorem isUnivalentSelfMap_dilation {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    IsUnivalentSelfMap (fun z ↦ a * z) a where
  differentiableOn := by fun_prop
  injOn z _ w _ h := mul_left_cancel₀ (by exact_mod_cast ha0.ne') h
  mapsTo z hz := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    nlinarith [norm_nonneg z]
  map_zero := by simp
  hasDerivAt := by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (a : ℂ)
  deriv_pos := ha0

-- The bound `a ≤ 1` is needed.
example : ¬ IsUnivalentSelfMap (fun z ↦ (2 : ℝ) * z) 2 := fun h ↦ by
  have := h.le_one
  norm_num at this

-- The dilation by `1 / 4` omits `1 / 2`, so it factors through a quadratic Blaschke product.
example : ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∃ ω₁ : ℂ → ℂ,
    IsUnivalentSelfMap ω₁ ((1 / 4 : ℝ) / (2 * √(1 / 2) / (1 + 1 / 2))) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ((1 / 4 : ℝ) : ℂ) * z =
        ω₁ z * (((2 * √(1 / 2) / (1 + 1 / 2) : ℝ) : ℂ) - κ * ω₁ z) /
          (1 - ((2 * √(1 / 2) / (1 + 1 / 2) : ℝ) : ℂ) * κ * ω₁ z) := by
  refine (isUnivalentSelfMap_dilation (a := 1 / 4) (by norm_num) (by norm_num)).exists_eq_quadratic
    (r := 1 / 2) (w := 1 / 2) (by norm_num) (by norm_num) rfl (by norm_num) ?_
  rintro ⟨z, hz, h⟩
  have h1 := congrArg norm h
  rw [mem_ball_zero_iff] at hz
  rw [norm_mul, Complex.norm_real] at h1
  norm_num at h1
  linarith

-- The dilates of the function `z / (1 - z)`, which is unbounded on the disc.
example : ∃ R : ℝ, 0 < R ∧
    IsUnivalentSelfMap (fun z ↦ ((1 / 2 : ℝ) : ℂ) * z / (1 - ((1 / 2 : ℝ) : ℂ) * z) / (R : ℂ))
      ((1 / 2) / R) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := by
    intro z hz h
    rw [mem_ball_zero_iff, ← sub_eq_zero.mp h, norm_one] at hz
    exact lt_irrefl _ hz
  refine exists_isUnivalentSelfMap_dilate (f := fun z ↦ z / (1 - z)) ?_ ?_ (by simp) ?_
    (by norm_num) (by norm_num)
  · exact differentiableOn_id.fun_div (by fun_prop) hne
  · intro z hz w hw h
    rw [div_eq_div_iff (hne z hz) (hne w hw)] at h
    linear_combination h
  · simpa using (hasDerivAt_id' (0 : ℂ)).fun_div ((hasDerivAt_id' (0 : ℂ)).const_sub 1) (by simp)

-- Test section: the inequality. For `N = 1` it is the bound `|ℓ'(0)| ≤ 2`.
example {ω ℓ : ℂ → ℂ} {α : ℝ} (hω : IsUnivalentSelfMap ω α) (hℓ : AnalyticAt ℂ ℓ 0)
    (hℓ0 : ℓ 0 = 0) (h : ∀ᶠ z in 𝓝 0, ω z = α * z * Complex.exp (ℓ z)) : ‖deriv ℓ 0‖ ≤ 2 := by
  have := hω.sum_logCoeff_nonpos hℓ hℓ0 h 1
  norm_num at this
  nlinarith [norm_nonneg (deriv ℓ 0)]

end MathlibExtTest.MilinInequality
