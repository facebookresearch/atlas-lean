/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The normalized cylindrical integral for a coordinate square

For an integer $d \ge 2$,

$$
\frac{\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d-1)/2)} \int_{-1}^{1} t^2 (1 - t^2)^{(d-3)/2}\,dt
= \frac{1}{d}.
$$

## Main results

* `normalized_cylindrical_integral`: the identity above.

## References

* J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, *Open and closed random walks with
  fixed edgelengths in $\mathbb R^d$*, author version dated 4 June 2018, *Journal of Physics A*
  **51** (2018), 434002, §3, proof of Proposition 9, p. 8, the displayed integral for the diagonal
  entry of the covariance matrix (not read; unverified)
-/

public section

namespace MathlibExt.Analysis.SpecialFunctions.NormalizedCylindricalIntegral

open Real Set MeasureTheory

/-- The reduction formula on $[-\pi/2, \pi/2]$, where the boundary terms vanish. -/
private theorem integral_cos_pow_add_two (n : ℕ) :
    ∫ θ in (-(π / 2))..(π / 2), cos θ ^ (n + 2) =
      (n + 1) / (n + 2) * ∫ θ in (-(π / 2))..(π / 2), cos θ ^ n := by
  rw [integral_cos_pow]
  simp

/-- The normalizing factor is the reciprocal of $\int_{-\pi/2}^{\pi/2} \cos^n\theta\,d\theta$. -/
private theorem gamma_ratio_mul_integral_cos_pow (n : ℕ) :
    Real.Gamma ((n + 2) / 2) / (√π * Real.Gamma ((n + 1) / 2)) *
      ∫ θ in (-(π / 2))..(π / 2), cos θ ^ n = 1 := by
  -- Two-step induction on `n`: `Γ(s + 1) = s Γ(s)` matches the reduction formula.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hs : 0 < √π := Real.sqrt_pos.2 pi_pos
    match n with
    | 0 =>
      have h : √π * √π = π := Real.mul_self_sqrt pi_pos.le
      norm_num [Real.Gamma_one_half_eq]
      field_simp
      linarith
    | 1 =>
      have h3 : ((1 : ℕ) + 2 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      rw [h3, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      norm_num
      field_simp
    | n + 2 =>
      have h1 : (((n + 2 : ℕ) : ℝ) + 2) / 2 = ((n : ℝ) + 2) / 2 + 1 := by push_cast; ring
      have h2 : (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 := by push_cast; ring
      rw [h1, h2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
        integral_cos_pow_add_two]
      have hΓa := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 2) / 2 by positivity)
      have hΓb := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
      refine Eq.trans ?_ (ih n (by omega))
      field_simp

/-- $\int_{-\pi/2}^{\pi/2} \sin^2\theta \cos^n\theta\,d\theta$ is $\frac{1}{n + 2}$ times
$\int_{-\pi/2}^{\pi/2} \cos^n\theta\,d\theta$. -/
private theorem integral_sin_sq_mul_cos_pow (n : ℕ) :
    ∫ θ in (-(π / 2))..(π / 2), sin θ ^ 2 * cos θ ^ n =
      (∫ θ in (-(π / 2))..(π / 2), cos θ ^ n) / (n + 2) := by
  have h : ∀ θ, sin θ ^ 2 * cos θ ^ n = cos θ ^ n - cos θ ^ (n + 2) := fun θ => by
    rw [sin_sq]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_cos_pow_add_two]
  field_simp
  ring

/-- $\int_{-1}^{1} t^2 (1 - t^2)^{(n-1)/2}\,dt$ equals
$\int_{-\pi/2}^{\pi/2} \sin^2\theta \cos^n\theta\,d\theta$. -/
private theorem integral_sq_mul_one_sub_sq_rpow (n : ℕ) :
    ∫ t in Icc (-1 : ℝ) 1, t ^ 2 * (1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) =
      ∫ θ in (-(π / 2))..(π / 2), sin θ ^ 2 * cos θ ^ n := by
  have himg : sin '' Ioo (-(π / 2)) (π / 2) = Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      constructor
      · rw [show (-1 : ℝ) = sin (-(π / 2)) by rw [sin_neg, sin_pi_div_two]]
        exact strictMonoOn_sin ⟨le_refl _, by linarith [pi_pos]⟩ ⟨h1.le, h2.le⟩ h1
      · rw [← sin_pi_div_two]
        exact strictMonoOn_sin ⟨h1.le, h2.le⟩ ⟨by linarith [pi_pos], le_refl _⟩ h2
    · rintro ⟨h1, h2⟩
      exact ⟨arcsin t, ⟨neg_pi_div_two_lt_arcsin.2 h1, arcsin_lt_pi_div_two.2 h2⟩,
        sin_arcsin h1.le h2.le⟩
  rw [integral_Icc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (hasDerivAt_sin θ).hasDerivWithinAt) (injOn_sin.mono Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo hθ
  simp only [smul_eq_mul, abs_of_pos hc]
  rw [← cos_sq' θ, ← Real.rpow_natCast (cos θ) 2, ← Real.rpow_mul hc.le]
  have e : ((2 : ℕ) : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 := by push_cast; ring
  rw [e]
  have h2 : cos θ * cos θ ^ ((n : ℝ) - 1) = cos θ ^ n := by
    rw [mul_comm, ← Real.rpow_add_one hc.ne', sub_add_cancel, Real.rpow_natCast]
  calc cos θ * (sin θ ^ 2 * cos θ ^ ((n : ℝ) - 1))
      = sin θ ^ 2 * (cos θ * cos θ ^ ((n : ℝ) - 1)) := by ring
    _ = sin θ ^ 2 * cos θ ^ n := by rw [h2]

/-- **Normalized cylindrical integral for a coordinate square.** Let $d \ge 2$ be an integer and
let $\Gamma$ denote the Euler gamma function. The normalized one-variable integral satisfies

$$
\frac{\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d-1)/2)} \int_{-1}^{1} t^2 (1 - t^2)^{(d-3)/2}\,dt
= \frac{1}{d}.
$$

Here the integral over $[-1, 1]$ is the Bochner integral over the closed interval, and
$(1 - t^2)^{(d-3)/2}$ is the real power; its value at the endpoints $t = \pm 1$ does not affect
the integral.

Source: as stated on the repository page `graph/roadmap/Analysis/potential-theory/`
`spherical-means-of-coordinate-products/normalized-cylindrical-integral-for-a-coordinate-square.md`,
which credits J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, *Open and closed random
walks with fixed edgelengths in $\mathbb R^d$*, author version dated 4 June 2018, *Journal of
Physics A* **51** (2018), 434002, §3, proof of Proposition 9, p. 8, the displayed integral for the
diagonal entry of the covariance matrix (not read; unverified). -/
theorem normalized_cylindrical_integral (d : ℕ) (hd : 2 ≤ d) :
    Real.Gamma (d / 2) / (√π * Real.Gamma ((d - 1) / 2)) *
      (∫ t in Icc (-1 : ℝ) 1, t ^ 2 * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) = 1 / d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  -- Substitute `t = sin θ`, reduce `sin² θ cos^n θ` to `cos^n θ / (n + 2)`, and use that the
  -- normalizing factor is the reciprocal of `∫ cos^n θ` over `[-π/2, π/2]`.
  have h3 : (((n + 2 : ℕ) : ℝ) - 3) / 2 = ((n : ℝ) - 1) / 2 := by push_cast; ring
  rw [h3, integral_sq_mul_one_sub_sq_rpow, integral_sin_sq_mul_cos_pow]
  have key := gamma_ratio_mul_integral_cos_pow n
  have e1 : ((n + 2 : ℕ) : ℝ) / 2 = ((n : ℝ) + 2) / 2 := by push_cast; ring
  have e2 : (((n + 2 : ℕ) : ℝ) - 1) / 2 = ((n : ℝ) + 1) / 2 := by push_cast; ring
  rw [e1, e2, ← mul_div_assoc, key]
  push_cast
  ring

end MathlibExt.Analysis.SpecialFunctions.NormalizedCylindricalIntegral
