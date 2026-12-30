/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Calculus of two variables on `ℝ × ℝ`

The two partial derivatives `ValueDistribution.dx` and `ValueDistribution.dy` of a function on
`ℝ × ℝ`, and the fact that a smooth function satisfying the sub-mean-value inequality on small
circles has non-negative Laplacian.
-/

@[expose] public section

open Set MeasureTheory Real Filter Topology
open scoped ContDiff

namespace ValueDistribution

/-- The derivative in the first variable of a function on `ℝ × ℝ`. -/
noncomputable def dx (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (1, 0)

/-- The derivative in the second variable of a function on `ℝ × ℝ`. -/
noncomputable def dy (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (0, 1)

/-- The mean of `g` over the Euclidean circle of radius `r` about `x`. -/
noncomputable def circleMean (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ α in 0..2 * π, g (x.1 + r * cos α, x.2 + r * sin α)

variable {g : ℝ × ℝ → ℝ}

theorem contDiff_dx (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dx g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_dy (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dy g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_apply_eq (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c d : ℝ) :
    fderiv ℝ g p (c, d) = c * dx g p + d * dy g p := by
  have : ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) := by simp
  rw [this, map_add, map_smul, map_smul]
  rfl

-- The derivative along a line.
theorem hasDerivAt_comp_line (hg : ContDiff ℝ ∞ g) (x : ℝ × ℝ) (c d t : ℝ) :
    HasDerivAt (fun t ↦ g (x.1 + t * c, x.2 + t * d))
      (c * dx g (x.1 + t * c, x.2 + t * d) + d * dy g (x.1 + t * c, x.2 + t * d)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (x.1 + t * c, x.2 + t * d)) (c, d) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x.1 + t * c) c t := by
      simpa using ((hasDerivAt_id t).mul_const c).const_add x.1
    have h2 : HasDerivAt (fun t : ℝ ↦ x.2 + t * d) d t := by
      simpa using ((hasDerivAt_id t).mul_const d).const_add x.2
    exact h1.prodMk h2
  have h2 : HasFDerivAt g (fderiv ℝ g (x.1 + t * c, x.2 + t * d)) (x.1 + t * c, x.2 + t * d) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  rw [fderiv_apply_eq] at h3
  exact h3

theorem hasDerivAt_dx (hg : ContDiff ℝ ∞ g) (s θ : ℝ) :
    HasDerivAt (fun s ↦ g (s, θ)) (dx g (s, θ)) s := by
  have := hasDerivAt_comp_line hg (0, θ) 1 0 s
  simpa using this

theorem hasDerivAt_dy (hg : ContDiff ℝ ∞ g) (s θ : ℝ) :
    HasDerivAt (fun θ ↦ g (s, θ)) (dy g (s, θ)) θ := by
  have := hasDerivAt_comp_line hg (s, 0) 0 1 θ
  simpa using this

-- A second-order Taylor bound from above on `[0, r]`.
private theorem le_taylor_two {φ φ' φ'' : ℝ → ℝ} {r C : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hC : ∀ t ∈ Icc 0 r, φ'' t ≤ C) : φ r ≤ φ 0 + r * φ' 0 + r ^ 2 / 2 * C := by
  have key1 : ∀ t ∈ Icc 0 r, φ' t ≤ φ' 0 + t * C := by
    have hanti : AntitoneOn (fun t ↦ φ' t - t * C) (Icc 0 r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
        (f' := fun t ↦ φ'' t - 1 * C) ?_ ?_ ?_
      · exact ((continuous_iff_continuousAt.2 fun t ↦ (h2 t).continuousAt).sub
          (continuous_id.mul continuous_const)).continuousOn
      · exact fun t _ ↦ ((h2 t).sub ((hasDerivAt_id t).mul_const C)).hasDerivWithinAt
      · intro t ht
        have := hC t (interior_subset ht)
        linarith
    intro t ht
    have := hanti ⟨le_rfl, hr⟩ ht ht.1
    simp only at this
    linarith
  have hanti : AntitoneOn (fun t ↦ φ t - (t * φ' 0 + t ^ 2 / 2 * C)) (Icc 0 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r)
      (f' := fun t ↦ φ' t - (φ' 0 + t * C)) ?_ ?_ ?_
    · exact ((continuous_iff_continuousAt.2 fun t ↦ (h1 t).continuousAt).sub
        (by fun_prop)).continuousOn
    · intro t _
      refine ((h1 t).sub ?_).hasDerivWithinAt
      have e1 : HasDerivAt (fun t : ℝ ↦ t * φ' 0) (φ' 0) t := by
        simpa using (hasDerivAt_id t).mul_const (φ' 0)
      have e2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * C) (t * C) t := by
        have := ((hasDerivAt_pow 2 t).div_const 2).mul_const C
        convert this using 1
        simp
      exact e1.add e2
    · intro t ht
      have := key1 t (interior_subset ht)
      linarith
  have := hanti ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  simp only at this
  nlinarith

/-- If a smooth function `g` on `ℝ × ℝ` satisfies the sub-mean-value inequality on all circles about
`x` of radius less than some `r₀ > 0`, its Laplacian at `x` is non-negative. -/
theorem dx_dx_add_dy_dy_nonneg (hg : ContDiff ℝ ∞ g) {x : ℝ × ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ r, 0 < r → r < r₀ → g x ≤ circleMean g x r) :
    0 ≤ dx (dx g) x + dy (dy g) x := by
  by_contra! hneg
  set L := dx (dx g) x + dy (dy g) x with hL
  -- the second derivative in the direction `(cos α, sin α)`
  let H : ℝ → ℝ × ℝ → ℝ := fun α p ↦ cos α ^ 2 * dx (dx g) p + sin α ^ 2 * dy (dy g) p +
    cos α * sin α * (dy (dx g) p + dx (dy g) p)
  have hc1 := (contDiff_dx (contDiff_dx hg)).continuous
  have hc2 := (contDiff_dy (contDiff_dy hg)).continuous
  have hc3 := (contDiff_dy (contDiff_dx hg)).continuous
  have hc4 := (contDiff_dx (contDiff_dy hg)).continuous
  -- near `x` it exceeds its value at `x` by little, uniformly in `α`
  obtain ⟨δ, hδ, hH⟩ : ∃ δ > 0, ∀ p, dist p x < δ → ∀ α, H α p ≤ H α x - L / 8 := by
    have hη : 0 < -L / 32 := by linarith
    have e1 := (Metric.continuousAt_iff.1 (hc1.continuousAt (x := x))) (-L / 32) hη
    have e2 := (Metric.continuousAt_iff.1 (hc2.continuousAt (x := x))) (-L / 32) hη
    have e3 := (Metric.continuousAt_iff.1 (hc3.continuousAt (x := x))) (-L / 32) hη
    have e4 := (Metric.continuousAt_iff.1 (hc4.continuousAt (x := x))) (-L / 32) hη
    obtain ⟨δ₁, hδ₁, h1⟩ := e1
    obtain ⟨δ₂, hδ₂, h2⟩ := e2
    obtain ⟨δ₃, hδ₃, h3⟩ := e3
    obtain ⟨δ₄, hδ₄, h4⟩ := e4
    refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun p hp α ↦ ?_⟩
    simp only [lt_min_iff] at hp
    have a1 := abs_lt.1 (h1 hp.1.1)
    have a2 := abs_lt.1 (h2 hp.1.2)
    have a3 := abs_lt.1 (h3 hp.2.1)
    have a4 := abs_lt.1 (h4 hp.2.2)
    have hcs := cos_sq_add_sin_sq α
    have b1 : cos α ^ 2 * (dx (dx g) p - dx (dx g) x) ≤ -L / 32 := by
      nlinarith [sq_nonneg (cos α), sq_nonneg (sin α)]
    have b2 : sin α ^ 2 * (dy (dy g) p - dy (dy g) x) ≤ -L / 32 := by
      nlinarith [sq_nonneg (cos α), sq_nonneg (sin α)]
    have b3 : cos α * sin α * ((dy (dx g) p + dx (dy g) p) - (dy (dx g) x + dx (dy g) x)) ≤
        -L / 16 := by
      have hcs' : |cos α * sin α| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_cos_le_one α) (abs_sin_le_one α) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
      have : |(dy (dx g) p + dx (dy g) p) - (dy (dx g) x + dx (dy g) x)| ≤ -L / 16 := by
        rw [abs_le]
        constructor <;> linarith
      calc _ ≤ |cos α * sin α * ((dy (dx g) p + dx (dy g) p) - (dy (dx g) x + dx (dy g) x))| :=
            le_abs_self _
        _ ≤ 1 * (-L / 16) := by
            rw [abs_mul]
            exact mul_le_mul hcs' this (abs_nonneg _) zero_le_one
        _ = -L / 16 := one_mul _
    simp only [H]
    nlinarith
  set r := min (δ / 2) (r₀ / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrr₀ : r < r₀ := (min_le_right _ _).trans_lt (by linarith)
  have hpt (α : ℝ) : g (x.1 + r * cos α, x.2 + r * sin α) ≤
      g x + r * (cos α * dx g x + sin α * dy g x) + r ^ 2 / 2 * (H α x - L / 8) := by
    have h1 (t : ℝ) := hasDerivAt_comp_line hg x (cos α) (sin α) t
    have h2 (t : ℝ) : HasDerivAt (fun t ↦ cos α * dx g (x.1 + t * cos α, x.2 + t * sin α) +
        sin α * dy g (x.1 + t * cos α, x.2 + t * sin α))
        (H α (x.1 + t * cos α, x.2 + t * sin α)) t := by
      have h3 := ((hasDerivAt_comp_line (contDiff_dx hg) x (cos α) (sin α) t).const_mul
        (cos α)).add ((hasDerivAt_comp_line (contDiff_dy hg) x (cos α) (sin α) t).const_mul
        (sin α))
      convert h3 using 1
      simp only [H]
      ring
    have h3 := le_taylor_two hr0.le h1 h2 (C := H α x - L / 8) (fun t ht ↦ by
      refine hH _ ?_ α
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
      have hc := abs_cos_le_one α
      have hs := abs_sin_le_one α
      constructor <;> nlinarith [ht.1, ht.2, abs_nonneg (cos α), abs_nonneg (sin α)])
    simpa using h3
  have hint : ∫ α in 0..2 * π, g (x.1 + r * cos α, x.2 + r * sin α) ≤
      ∫ α in 0..2 * π, (g x + r * (cos α * dx g x + sin α * dy g x) +
        r ^ 2 / 2 * (H α x - L / 8)) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun α _ ↦ hpt α
    · exact (hg.continuous.comp (by fun_prop)).intervalIntegrable _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hval : ∫ α in 0..2 * π, (g x + r * (cos α * dx g x + sin α * dy g x) +
        r ^ 2 / 2 * (H α x - L / 8)) = 2 * π * (g x + r ^ 2 / 4 * L - r ^ 2 / 16 * L) := by
    have e : ∀ α, (g x + r * (cos α * dx g x + sin α * dy g x) + r ^ 2 / 2 * (H α x - L / 8)) =
        (g x - r ^ 2 / 16 * L) + (r * dx g x) * cos α + (r * dy g x) * sin α +
        (r ^ 2 / 2 * dx (dx g) x) * cos α ^ 2 + (r ^ 2 / 2 * dy (dy g) x) * sin α ^ 2 +
        (r ^ 2 / 2 * (dy (dx g) x + dx (dy g) x)) * (sin α * cos α) := by
      intro α
      simp only [H]
      ring
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin, integral_cos_sq,
      integral_sin_sq, integral_sin_mul_cos₁, intervalIntegral.integral_const]
    · simp only [sin_two_pi, cos_two_pi, sin_zero, cos_zero, smul_eq_mul]
      rw [hL]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := h r hr0 hrr₀
  rw [circleMean] at h1
  have h2 : (2 * π)⁻¹ * ∫ α in 0..2 * π, g (x.1 + r * cos α, x.2 + r * sin α) ≤
      g x + r ^ 2 / 4 * L - r ^ 2 / 16 * L := by
    rw [hval] at hint
    calc _ ≤ (2 * π)⁻¹ * (2 * π * (g x + r ^ 2 / 4 * L - r ^ 2 / 16 * L)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by field_simp
  nlinarith [sq_pos_of_pos hr0]

end ValueDistribution
