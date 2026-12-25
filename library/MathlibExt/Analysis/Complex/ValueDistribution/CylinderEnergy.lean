/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.PlaneCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Smooth functions with non-negative Laplacian on a cylinder

For a smooth function `g` on `ℝ × ℝ` with `0 ≤ Δ g`, the two tent-weighted integrals of forward
minus backward slopes in `tent_inequality_of_contDiff` have non-negative sum for positive widths.
If `g ≥ 0` and `g` is `2π`-periodic in the second variable, `∫ χ |∇g|² ≤ (1 / 2) ∫ χ'' g²` on
`[a, b] × [0, 2π]` for `a ≤ b` and any non-negative `C²` weight `χ` in the first variable with
`χ` and `χ'` zero at both endpoints.
-/

@[expose] public section

open Set MeasureTheory Real Filter Topology Function
open scoped ContDiff

namespace ValueDistribution

-- Interchange of two interval integrals of a continuous function.
theorem intervalIntegral_swap_of_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The tent function `max 0 (min (1 + u / h₁) (1 - u / h₂))`, with division by zero equal to zero.
For `h₁ > 0` and `h₂ > 0` it is piecewise linear, equals `1` at `0` and vanishes at and beyond
the endpoints `-h₁` and `h₂`. -/
noncomputable def tent (h₁ h₂ u : ℝ) : ℝ := max 0 (min (1 + u / h₁) (1 - u / h₂))

theorem continuous_tent (h₁ h₂ : ℝ) : Continuous (tent h₁ h₂) := by
  unfold tent
  fun_prop

theorem tent_nonneg (h₁ h₂ u : ℝ) : 0 ≤ tent h₁ h₂ u := le_max_left _ _

variable {h₁ h₂ : ℝ}

theorem tent_of_nonpos (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {u : ℝ} (hu : -h₁ ≤ u) (hu' : u ≤ 0) :
    tent h₁ h₂ u = 1 + u / h₁ := by
  have h1 : 0 ≤ 1 + u / h₁ := by
    rw [← sub_neg_eq_add, sub_nonneg, neg_le, le_div_iff₀ hh₁]
    linarith
  have h2 : u / h₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu' hh₁.le
  have h3 : u / h₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu' hh₂.le
  rw [tent, min_eq_left (by linarith), max_eq_right h1]

theorem tent_of_nonneg (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ h₂) :
    tent h₁ h₂ u = 1 - u / h₂ := by
  have h1 : 0 ≤ 1 - u / h₂ := by
    rw [sub_nonneg, div_le_iff₀ hh₂]
    linarith
  have h2 : 0 ≤ u / h₁ := by positivity
  have h3 : 0 ≤ u / h₂ := by positivity
  rw [tent, min_eq_right (by linarith), max_eq_right h1]

theorem tent_le_one (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (u : ℝ) : tent h₁ h₂ u ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total u 0 with h | h
  · exact (min_le_left _ _).trans (by linarith [div_nonpos_of_nonpos_of_nonneg h hh₁.le])
  · exact (min_le_right _ _).trans (by linarith [show 0 ≤ u / h₂ by positivity])

-- The integral of a second derivative against a tent function.
theorem integral_tent_mul_deriv_two (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t) (hc : Continuous φ'')
    (σ : ℝ) :
    ∫ u in -h₁..h₂, tent h₁ h₂ u * φ'' (σ + u) =
      φ (σ - h₁) / h₁ + φ (σ + h₂) / h₂ - (1 / h₁ + 1 / h₂) * φ σ := by
  have hc' : Continuous φ' := continuous_iff_continuousAt.2 fun t ↦ (h2 t).continuousAt
  have hd1 (u : ℝ) : HasDerivAt (fun u ↦ φ (σ + u)) (φ' (σ + u)) u := by
    simpa using (h1 (σ + u)).comp_const_add σ u
  have hd2 (u : ℝ) : HasDerivAt (fun u ↦ φ' (σ + u)) (φ'' (σ + u)) u := by
    simpa using (h2 (σ + u)).comp_const_add σ u
  have hint (a b : ℝ) : IntervalIntegrable (fun u ↦ tent h₁ h₂ u * φ'' (σ + u)) volume a b :=
    ((continuous_tent h₁ h₂).mul (hc.comp (by fun_prop))).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-h₁) 0) (hint 0 h₂)]
  have e1 : ∫ u in -h₁..0, tent h₁ h₂ u * φ'' (σ + u) =
      ∫ u in -h₁..0, (1 + u / h₁) * φ'' (σ + u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [tent_of_nonpos hh₁ hh₂ hu.1 hu.2]
  have e2 : ∫ u in 0..h₂, tent h₁ h₂ u * φ'' (σ + u) =
      ∫ u in 0..h₂, (1 - u / h₂) * φ'' (σ + u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hh₂.le] at hu
    simp only [tent_of_nonneg hh₁ hh₂ hu.1 hu.2]
  have hci : Continuous fun u ↦ φ'' (σ + u) := hc.comp (by fun_prop)
  have hci' : Continuous fun u ↦ φ' (σ + u) := hc'.comp (by fun_prop)
  have f1 : ∫ u in -h₁..0, φ' (σ + u) = φ σ - φ (σ - h₁) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd1 u)
      (hci'.intervalIntegrable _ _)]
    simp [sub_eq_add_neg]
  have f2 : ∫ u in 0..h₂, φ' (σ + u) = φ (σ + h₂) - φ σ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd1 u)
      (hci'.intervalIntegrable _ _)]
    simp
  have g1 : ∫ u in -h₁..0, (1 + u / h₁) * φ'' (σ + u) = φ' σ - (φ σ - φ (σ - h₁)) / h₁ := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ ↦ 1 / h₁)
      (fun u _ ↦ by simpa using ((hasDerivAt_id u).div_const h₁).const_add 1) (fun u _ ↦ hd2 u)
      (continuous_const.intervalIntegrable _ _) (hci.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, f1]
    have : -h₁ / h₁ = -1 := by field_simp
    rw [this]
    simp
    ring
  have g2 : ∫ u in 0..h₂, (1 - u / h₂) * φ'' (σ + u) = -φ' σ + (φ (σ + h₂) - φ σ) / h₂ := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ ↦ -(1 / h₂))
      (fun u _ ↦ by simpa using ((hasDerivAt_id u).div_const h₂).const_sub 1) (fun u _ ↦ hd2 u)
      (continuous_const.intervalIntegrable _ _) (hci.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, f2]
    have : h₂ / h₂ = 1 := by field_simp
    rw [this]
    simp
    ring
  rw [e1, e2, g1, g2]
  ring

-- **Tent inequality** for a smooth function with non-negative Laplacian: the integral of `Δ g`
-- against `tent h₁ h₂ u * tent τ τ β`, written in terms of the values of `g`.
theorem tent_inequality_of_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hΔ : ∀ p, 0 ≤ dx (dx g) p + dy (dy g) p) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {τ : ℝ} (hτ : 0 < τ)
    (σ θ : ℝ) :
    0 ≤ (∫ β in -τ..τ, tent τ τ β * (g (σ - h₁, θ + β) / h₁ + g (σ + h₂, θ + β) / h₂ -
        (1 / h₁ + 1 / h₂) * g (σ, θ + β))) +
      ∫ u in -h₁..h₂, tent h₁ h₂ u *
        ((g (σ + u, θ - τ) + g (σ + u, θ + τ) - 2 * g (σ + u, θ)) / τ) := by
  have c1 := (contDiff_dx (contDiff_dx hg)).continuous
  have c2 := (contDiff_dy (contDiff_dy hg)).continuous
  have t1 := continuous_tent h₁ h₂
  have t2 := continuous_tent τ τ
  have e1 : ∀ β, tent τ τ β * (g (σ - h₁, θ + β) / h₁ + g (σ + h₂, θ + β) / h₂ -
      (1 / h₁ + 1 / h₂) * g (σ, θ + β)) =
      ∫ u in -h₁..h₂, tent τ τ β * (tent h₁ h₂ u * dx (dx g) (σ + u, θ + β)) := by
    intro β
    rw [intervalIntegral.integral_const_mul, integral_tent_mul_deriv_two hh₁ hh₂
      (φ := fun s ↦ g (s, θ + β)) (φ' := fun s ↦ dx g (s, θ + β))
      (φ'' := fun s ↦ dx (dx g) (s, θ + β)) (fun s ↦ hasDerivAt_dx hg s _)
      (fun s ↦ hasDerivAt_dx (contDiff_dx hg) s _) (c1.comp (by fun_prop)) σ]
  have e2 : ∀ u, tent h₁ h₂ u *
      ((g (σ + u, θ - τ) + g (σ + u, θ + τ) - 2 * g (σ + u, θ)) / τ) =
      ∫ β in -τ..τ, tent h₁ h₂ u * (tent τ τ β * dy (dy g) (σ + u, θ + β)) := by
    intro u
    rw [intervalIntegral.integral_const_mul, integral_tent_mul_deriv_two hτ hτ
      (φ := fun t ↦ g (σ + u, t)) (φ' := fun t ↦ dy g (σ + u, t))
      (φ'' := fun t ↦ dy (dy g) (σ + u, t)) (fun t ↦ hasDerivAt_dy hg _ t)
      (fun t ↦ hasDerivAt_dy (contDiff_dy hg) _ t) (c2.comp (by fun_prop)) θ]
    ring
  simp only [e1, e2]
  have f1 : Continuous (uncurry fun β u ↦
      tent τ τ β * (tent h₁ h₂ u * dx (dx g) (σ + u, θ + β))) := by
    simp only [uncurry_def]
    fun_prop
  have f2 : Continuous (uncurry fun u β ↦
      tent h₁ h₂ u * (tent τ τ β * dy (dy g) (σ + u, θ + β))) := by
    simp only [uncurry_def]
    fun_prop
  rw [intervalIntegral_swap_of_continuous f1 (by linarith) (by linarith),
    ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ ?_
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_nonneg (by linarith) fun β _ ↦ ?_
      have h1 := hΔ (σ + u, θ + β)
      have h2 := tent_nonneg h₁ h₂ u
      have h3 := tent_nonneg τ τ β
      calc (0 : ℝ) ≤ tent h₁ h₂ u * tent τ τ β *
            (dx (dx g) (σ + u, θ + β) + dy (dy g) (σ + u, θ + β)) := by positivity
        _ = _ := by ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u β ↦ tent τ τ β * (tent h₁ h₂ u * dx (dx g) (σ + u, θ + β)))
      (by simp only [uncurry_def]; fun_prop) _ _).intervalIntegrable _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      f2 _ _).intervalIntegrable _ _

-- **Energy inequality** on a cylinder: if `g` is smooth, `2π`-periodic in the second variable and
-- `g ≥ 0`, `Δ g ≥ 0` where `χ ≠ 0`, then `∫ χ |∇ g|² ≤ (1 / 2) ∫ χ'' g ^ 2`.
theorem integral_mul_grad_sq_le_of_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : ∀ s θ, g (s, θ + 2 * π) = g (s, θ))
    {χ χ' χ'' : ℝ → ℝ} (hχ0 : ∀ s, 0 ≤ χ s) (hχ1 : ∀ s, HasDerivAt χ (χ' s) s)
    (hχ2 : ∀ s, HasDerivAt χ' (χ'' s) s) (hχc : Continuous χ'')
    (hsub : ∀ s θ, χ s ≠ 0 → 0 ≤ g (s, θ) * (dx (dx g) (s, θ) + dy (dy g) (s, θ)))
    {a b : ℝ} (hab : a ≤ b) (hχa : χ a = 0) (hχb : χ b = 0) (hχ'a : χ' a = 0) (hχ'b : χ' b = 0) :
    ∫ s in a..b, ∫ θ in 0..2 * π, χ s * (dx g (s, θ) ^ 2 + dy g (s, θ) ^ 2) ≤
      (1 / 2) * ∫ s in a..b, ∫ θ in 0..2 * π, χ'' s * g (s, θ) ^ 2 := by
  have c0 := hg.continuous
  have c1 := (contDiff_dx hg).continuous
  have c2 := (contDiff_dy hg).continuous
  have c11 := (contDiff_dx (contDiff_dx hg)).continuous
  have c22 := (contDiff_dy (contDiff_dy hg)).continuous
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s ↦ (hχ1 s).continuousAt
  have cχ' : Continuous χ' := continuous_iff_continuousAt.2 fun s ↦ (hχ2 s).continuousAt
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  -- integration by parts in the first variable
  have hs (θ : ℝ) : ∫ s in a..b, χ'' s * g (s, θ) ^ 2 =
      ∫ s in a..b, χ s * (2 * (dx g (s, θ) ^ 2 + g (s, θ) * dx (dx g) (s, θ))) := by
    have d1 (s : ℝ) : HasDerivAt (fun s ↦ g (s, θ) ^ 2) (2 * (g (s, θ) * dx g (s, θ))) s := by
      have := (hasDerivAt_dx hg s θ).pow 2
      convert this using 1
      simp
      ring
    have d2 (s : ℝ) : HasDerivAt (fun s ↦ 2 * (g (s, θ) * dx g (s, θ)))
        (2 * (dx g (s, θ) ^ 2 + g (s, θ) * dx (dx g) (s, θ))) s := by
      have := ((hasDerivAt_dx hg s θ).mul (hasDerivAt_dx (contDiff_dx hg) s θ)).const_mul 2
      convert this using 1
      ring
    have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun s ↦ χ s) (v := fun s ↦ 2 * (g (s, θ) * dx g (s, θ))) (fun s _ ↦ hχ1 s)
      (fun s _ ↦ d2 s) (cχ'.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun s ↦ χ' s) (v := fun s ↦ g (s, θ) ^ 2) (fun s _ ↦ hχ2 s)
      (fun s _ ↦ d1 s) (hχc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [hχa, hχb, hχ'a, hχ'b, zero_mul, sub_self, zero_sub] at i1 i2
    rw [i1, i2, neg_neg]
  -- integration in the second variable
  have hθ (s : ℝ) : ∫ θ in 0..2 * π, χ s * (2 * (dy g (s, θ) ^ 2 + g (s, θ) * dy (dy g) (s, θ))) =
      0 := by
    have d2 (θ : ℝ) : HasDerivAt (fun θ ↦ 2 * (g (s, θ) * dy g (s, θ)))
        (2 * (dy g (s, θ) ^ 2 + g (s, θ) * dy (dy g) (s, θ))) θ := by
      have := ((hasDerivAt_dy hg s θ).mul (hasDerivAt_dy (contDiff_dy hg) s θ)).const_mul 2
      convert this using 1
      ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ d2 θ) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have e1 : g (s, 2 * π) = g (s, 0) := by simpa using hper s 0
    have e2 : dy g (s, 2 * π) = dy g (s, 0) := by
      have h1 := hasDerivAt_dy hg s 0
      have h2 := (hasDerivAt_dy hg s (0 + 2 * π)).comp_add_const 0 (2 * π)
      have h3 : (fun θ ↦ g (s, θ + 2 * π)) = fun θ ↦ g (s, θ) := funext fun θ ↦ hper s θ
      rw [h3, zero_add] at h2
      exact h2.unique h1
    rw [e1, e2]
    simp
  have i1 (f : ℝ → ℝ → ℝ) (hf : Continuous (uncurry f)) :
      IntervalIntegrable (fun s ↦ ∫ θ in 0..2 * π, f s θ) volume a b :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf _ _).intervalIntegrable _ _
  have key : ∫ s in a..b, ∫ θ in 0..2 * π, χ'' s * g (s, θ) ^ 2 =
      ∫ s in a..b, ∫ θ in 0..2 * π, χ s * (2 * (dx g (s, θ) ^ 2 + dy g (s, θ) ^ 2) +
        2 * (g (s, θ) * (dx (dx g) (s, θ) + dy (dy g) (s, θ)))) := by
    rw [intervalIntegral_swap_of_continuous (f := fun s θ ↦ χ'' s * g (s, θ) ^ 2)
      (by simp only [uncurry_def]; fun_prop) hab h2π,
      intervalIntegral.integral_congr fun θ _ ↦ hs θ]
    rw [intervalIntegral_swap_of_continuous (f := fun θ s ↦ χ s * (2 * (dx g (s, θ) ^ 2 +
      g (s, θ) * dx (dx g) (s, θ)))) (by simp only [uncurry_def]; fun_prop) h2π hab]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    calc ∫ θ in 0..2 * π, χ s * (2 * (dx g (s, θ) ^ 2 + g (s, θ) * dx (dx g) (s, θ)))
        = (∫ θ in 0..2 * π, χ s * (2 * (dx g (s, θ) ^ 2 + g (s, θ) * dx (dx g) (s, θ)))) +
          ∫ θ in 0..2 * π, χ s * (2 * (dy g (s, θ) ^ 2 + g (s, θ) * dy (dy g) (s, θ))) := by
          rw [hθ s, add_zero]
      _ = ∫ θ in 0..2 * π, (χ s * (2 * (dx g (s, θ) ^ 2 + g (s, θ) * dx (dx g) (s, θ))) +
          χ s * (2 * (dy g (s, θ) ^ 2 + g (s, θ) * dy (dy g) (s, θ)))) :=
          (intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
      _ = _ := intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [key, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (i1 _ (by simp only [uncurry_def]; fun_prop))
    ((i1 _ (by simp only [uncurry_def]; fun_prop)).const_mul _) fun s _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h2π (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
  have h1 : 0 ≤ χ s * (g (s, θ) * (dx (dx g) (s, θ) + dy (dy g) (s, θ))) := by
    rcases eq_or_ne (χ s) 0 with h | h
    · rw [h, zero_mul]
    · exact mul_nonneg (hχ0 s) (hsub s θ h)
  nlinarith

end ValueDistribution
