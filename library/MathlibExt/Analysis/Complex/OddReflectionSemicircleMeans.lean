/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Semicircle means of an odd reflection across the real axis

Reflect a real function `u` oddly across the real axis: `F = u` on the closed upper half-plane and
`F(z) = -u(z̄)` below it. On a circle `x + r e^{iθ}` centred at a real point `x`, the lower
semicircle integral of `F` is minus the upper semicircle integral of `u`, so the angular mean of
`F` on that circle is `0`, which is `F(x)` when `u(x) = 0`.

## Main definitions

* `Complex.oddReflection u`: the odd reflection of `u` across the real axis.

## Main results

* `Complex.integral_oddReflection_lower_eq_neg`: the cancellation of the two semicircle integrals.
* `Complex.circleMean_oddReflection_eq_zero`: the angular mean of the odd reflection on a circle
  centred on the real axis is `0 = F(x)`.

## Implementation notes

On `(-π, 0)` the point `x + r e^{iθ}` lies in the open lower half-plane and its conjugate is
`x + r e^{-iθ}`; the reflection `θ ↦ -θ` (`intervalIntegral.integral_comp_neg`) carries the lower
integral to the upper one. At `θ = 0` the point is on the axis, where `F = u`, but a single point
does not affect the integral.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis* (§7.3.2; Theorem 7.2.5) (not read;
  unverified)][lebl2026gcca]
-/

open Real MeasureTheory Set ComplexConjugate

public section

namespace Complex

/-- **Odd reflection across the real axis.** For a real-valued function $u$ on $\mathbb{C}$, its
odd reflection $F$ is $F(z) = u(z)$ for $\operatorname{Im} z \ge 0$ (the real axis included) and
$F(z) = -u(\bar z)$ for $\operatorname{Im} z < 0$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§7.3.2, proof of Theorem 7.3.3,
p. 186) (not read; unverified)][lebl2026gcca]. -/
noncomputable def oddReflection (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.im then u z else -u (conj z)

/-- **The odd reflection on the lower semicircle.** Let $u : \mathbb{C} \to \mathbb{R}$ and let $F$
be its odd reflection across the real axis. For $x \in \mathbb{R}$, $r > 0$ and
$-\pi < \theta < 0$, the point $x + r e^{i\theta}$ lies below the real axis and its conjugate is
$x + r e^{-i\theta}$, so
$$F(x + r e^{i\theta}) = -u(x + r e^{-i\theta}).$$

Source: derived here. -/
theorem oddReflection_ofReal_add_mul_exp_of_neg (u : ℂ → ℝ) (x : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-π) 0) :
    oddReflection u (x + r * exp (θ * I)) = -u (x + r * exp ((-θ : ℝ) * I)) := by
  have hconj : conj ((x : ℂ) + r * exp (θ * I)) = (x : ℂ) + r * exp ((-θ : ℝ) * I) := by
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
    push_cast
    ring_nf
  have hsin : Real.sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
  have hneg : ¬ (0 ≤ ((x : ℂ) + r * exp (θ * I)).im) := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re,
      zero_add, zero_mul, add_zero, not_le]
    exact mul_neg_of_pos_of_neg hr hsin
  simp only [oddReflection, hneg, ite_false, hconj]

/-- **Cancellation of the semicircle integrals of an odd reflection.** Let
$u : \mathbb{C} \to \mathbb{R}$, let $F$ be its odd reflection across the real axis ($F = u$ on
$\operatorname{Im} z \ge 0$ and $F(z) = -u(\bar z)$ on $\operatorname{Im} z < 0$), and let
$x \in \mathbb{R}$ and $r > 0$. Then
$$\int_{-\pi}^0 F(x + r e^{i\theta})\,d\theta = -\int_0^\pi u(x + r e^{i\theta})\,d\theta,$$
the integrals being with respect to the angle. No property of $u$ is needed: for
$-\pi < \theta < 0$ the point lies below the axis and its conjugate is $x + r e^{-i\theta}$, and the
endpoints do not affect the integral; harmonicity, continuity, the vanishing of $u$ on the axis
and an ambient domain are not used. If $\theta \mapsto u(x + r e^{i\theta})$ is not integrable on
$[0, \pi]$, the lower integrand is not integrable on $[-\pi, 0]$ either; both integrals are then
$0$ by convention and the identity holds trivially.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§7.3.2, proof of Theorem 7.3.3,
p. 186) (not read; unverified)][lebl2026gcca]. The proof is derived here, as is the statement
without the page's hypotheses on $u$. -/
theorem integral_oddReflection_lower_eq_neg (u : ℂ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in (-π)..0, oddReflection u (x + r * exp (θ * I)) =
      -∫ θ in (0 : ℝ)..π, u (x + r * exp (θ * I)) := by
  have hlow : ∫ θ in (-π)..0, oddReflection u (x + r * exp (θ * I)) =
      ∫ θ in (-π)..0, -u (x + r * exp ((-θ : ℝ) * I)) := by
    refine intervalIntegral.integral_congr_uIoo fun θ hθ => ?_
    rw [uIoo_of_le (by linarith [pi_pos] : -π ≤ 0)] at hθ
    exact oddReflection_ofReal_add_mul_exp_of_neg u x hr hθ
  rw [hlow, intervalIntegral.integral_comp_neg (fun θ => -u (x + r * exp ((θ : ℂ) * I))),
    neg_zero, neg_neg, intervalIntegral.integral_neg]

/-- **The angular mean of an odd reflection on a circle centred on the real axis.** Let
$u : \mathbb{C} \to \mathbb{R}$, let $F$ be its odd reflection across the real axis, and let
$x \in \mathbb{R}$ and $r > 0$. Suppose that $u$ is continuous on the closed upper half
$\{z : |z - x| \le r,\ \operatorname{Im} z \ge 0\}$ of the disc and that $u(x) = 0$. Then the
angular mean of $F$ on the circle of radius $r$ about $x$ vanishes, and so does $F(x)$:
$$\frac{1}{2\pi}\int_{-\pi}^{\pi} F(x + r e^{i\theta})\,d\theta = 0 = F(x).$$
The page's vanishing of $u$ on the real axis is used only at the centre $x$; harmonicity of $u$
and an ambient domain are not used.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§7.3.2, proof of Theorem 7.3.3,
p. 186; the mean-value characterization in Theorem 7.2.5, p. 177) (not read;
unverified)][lebl2026gcca]. The proof is derived here, as is the statement under these weaker
hypotheses. -/
theorem circleMean_oddReflection_eq_zero {u : ℂ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (Metric.closedBall (x : ℂ) r ∩ {z | 0 ≤ z.im})) (hx : u x = 0) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, oddReflection u (x + r * exp (θ * I)) = 0 ∧
      oddReflection u x = 0 := by
  have him (θ : ℝ) : ((x : ℂ) + r * exp (θ * I)).im = r * Real.sin θ := by
    simp [exp_ofReal_mul_I_im]
  -- On `[0, π]` the circle runs through the closed upper half-disc, where `F = u` is continuous.
  have hupper : EqOn (fun θ : ℝ => oddReflection u (x + r * exp (θ * I)))
      (fun θ : ℝ => u (x + r * exp (θ * I))) (Icc 0 π) := by
    intro θ hθ
    have hnn : 0 ≤ ((x : ℂ) + r * exp (θ * I)).im := by
      rw [him]
      exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    simp only [oddReflection, hnn, ite_true]
  have hcont : ContinuousOn (fun θ : ℝ => u (x + r * exp (θ * I))) (Icc 0 π) := by
    refine hu.comp (by fun_prop) fun θ hθ => ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
    · change 0 ≤ ((x : ℂ) + r * exp (θ * I)).im
      rw [him]
      exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hint_u : IntervalIntegrable (fun θ : ℝ => u (x + r * exp (θ * I))) volume 0 π :=
    (hcont.mono (by rw [uIcc_of_le pi_pos.le])).intervalIntegrable
  have hint_up :
      IntervalIntegrable (fun θ : ℝ => oddReflection u (x + r * exp (θ * I))) volume 0 π :=
    hint_u.congr fun θ hθ =>
      (hupper (Ioc_subset_Icc_self (by rwa [uIoc_of_le pi_pos.le] at hθ))).symm
  -- On `[-π, 0]`, away from the endpoints, `F` is `-u` at the opposite angle.
  have hcont' : ContinuousOn (fun θ : ℝ => -u (x + r * exp ((-θ : ℝ) * I))) (Icc (-π) 0) := by
    have h := hcont.comp continuous_neg.continuousOn fun θ (hθ : θ ∈ Icc (-π) 0) =>
      (⟨by linarith [hθ.2], by linarith [hθ.1]⟩ : -θ ∈ Icc 0 π)
    exact h.neg
  have hint_low :
      IntervalIntegrable (fun θ : ℝ => oddReflection u (x + r * exp (θ * I))) volume (-π) 0 := by
    refine ((hcont'.mono (by rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ 0)])).intervalIntegrable
      ).congr_uIoo fun θ hθ => ?_
    rw [uIoo_of_le (by linarith [pi_pos] : -π ≤ 0)] at hθ
    exact (oddReflection_ofReal_add_mul_exp_of_neg u x hr hθ).symm
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals hint_low hint_up,
      integral_oddReflection_lower_eq_neg u x hr,
      intervalIntegral.integral_congr (hupper.mono (by rw [uIcc_of_le pi_pos.le]))]
    ring
  · simp [oddReflection, hx]

end Complex
