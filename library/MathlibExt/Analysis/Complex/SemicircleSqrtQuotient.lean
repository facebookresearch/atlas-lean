/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# A vanishing upper semicircle integral of a square-root quotient

Along the upper semicircle `z = R e^{it}`, `0 ≤ t ≤ π`, from `R` to `-R`, with `R > 1`, the
integrand `z^{1/2} / (z² + 1)` has modulus at most `√R / (R² - 1)`, and the arc has length `πR`.
Hence `|∫ z^{1/2} / (z² + 1) dz| ≤ πR√R / (R² - 1)`, which tends to `0` as `R → ∞`.

## Main results

* `Complex.norm_integral_upperSemicircle_cpow_half_div_le`: the bound, for `R > 1`.
* `Complex.tendsto_integral_upperSemicircle_cpow_half_div`: the integral tends to `0` as `R → ∞`.

## Implementation notes

The square root is the branch `z^{1/2} = √r e^{iθ/2}` for `z = re^{iθ}`, `r > 0`,
`-π/2 < θ < 3π/2`. On the arc `θ = t ∈ [0, π]`, which lies both in `(-π/2, 3π/2)` and in the
principal range `(-π, π]`, so this branch agrees at every point of the arc, including `-R`, with
Mathlib's principal power `z ^ (1/2 : ℂ)`, which the statements use. The bound follows from
`intervalIntegral.norm_integral_le_of_norm_le_const`, with `‖z ^ (1/2)‖ = √R` from
`Complex.norm_cpow_real` and `|z² + 1| ≥ R² - 1`.

## References

* [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4) (not read;
  unverified)][poncecampuzano2019complex]
-/

open Filter Topology Real

public section

namespace Complex

/-- **The semicircle bound for a square-root quotient.** For $R > 1$, let $C_R$ be the upper
semicircle $z = Re^{it}$, $0 \le t \le \pi$, traversed from $R$ to $-R$, write the oriented
integral as $\int_{C_R} g(z)\,dz = \int_0^\pi g(\gamma(t))\,\gamma'(t)\,dt$ with
$\gamma(t) = Re^{it}$, and let $z^{1/2} = \sqrt{r}\,e^{i\theta/2}$ for $z = re^{i\theta}$, $r > 0$,
$-\pi/2 < \theta < 3\pi/2$. Then
$$\left|\int_{C_R} \frac{z^{1/2}}{z^2 + 1}\,dz\right| \le \frac{\pi R \sqrt{R}}{R^2 - 1}.$$
On the arc, $\theta = t \in [0, \pi]$, which lies in both $(-\pi/2, 3\pi/2)$ and $(-\pi, \pi]$;
so at every point of the arc, including $-R$, this branch equals the principal power, which the
statement uses. Also $|z| = R > 1$ on the arc, so $z^2 + 1 \ne 0$.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4, Complex Integration, subsection
Properties, Example 4) (not read; unverified)][poncecampuzano2019complex]. The proof is derived
here. -/
theorem norm_integral_upperSemicircle_cpow_half_div_le {R : ℝ} (hR : 1 < R) :
    ‖∫ t in (0 : ℝ)..π, deriv (circleMap 0 R) t •
        ((circleMap 0 R t) ^ (1 / 2 : ℂ) / ((circleMap 0 R t) ^ 2 + 1))‖ ≤
      π * R * √R / (R ^ 2 - 1) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hden : 0 < R ^ 2 - 1 := by nlinarith
  -- On the arc the integrand has modulus at most `R √R / (R² - 1)`.
  have hbound (t : ℝ) : ‖deriv (circleMap 0 R) t •
      ((circleMap 0 R t) ^ (1 / 2 : ℂ) / ((circleMap 0 R t) ^ 2 + 1))‖ ≤
        R * √R / (R ^ 2 - 1) := by
    have hz : ‖circleMap 0 R t‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR0]
    have hsqrt : ‖(circleMap 0 R t) ^ (1 / 2 : ℂ)‖ = √R := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, hz,
        Real.sqrt_eq_rpow]
    have hlow : R ^ 2 - 1 ≤ ‖(circleMap 0 R t) ^ 2 + 1‖ := by
      have h := norm_sub_norm_le ((circleMap 0 R t) ^ 2) (-1)
      rw [norm_pow, hz, norm_neg, norm_one, sub_neg_eq_add] at h
      exact h
    rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one,
      abs_of_pos hR0, norm_div, hsqrt, mul_div_assoc]
    gcongr
  calc ‖∫ t in (0 : ℝ)..π, deriv (circleMap 0 R) t •
        ((circleMap 0 R t) ^ (1 / 2 : ℂ) / ((circleMap 0 R t) ^ 2 + 1))‖
      ≤ R * √R / (R ^ 2 - 1) * |π - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hbound t
    _ = π * R * √R / (R ^ 2 - 1) := by
        rw [sub_zero, abs_of_pos pi_pos]
        ring

/-- **The semicircle integral of a square-root quotient vanishes at infinity.** Let $C_R$ be the
upper semicircle $z = Re^{it}$, $0 \le t \le \pi$, traversed from $R$ to $-R$, with the oriented
integral $\int_{C_R} g(z)\,dz = \int_0^\pi g(\gamma(t))\,\gamma'(t)\,dt$, $\gamma(t) = Re^{it}$, and
the branch $z^{1/2} = \sqrt{r}\,e^{i\theta/2}$, $-\pi/2 < \theta < 3\pi/2$, which on the arc is
the principal power. Then
$$\lim_{R \to \infty} \int_{C_R} \frac{z^{1/2}}{z^2 + 1}\,dz = 0.$$

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4, Complex Integration, subsection
Properties, Example 4) (not read; unverified)][poncecampuzano2019complex]. The proof is derived
here. -/
theorem tendsto_integral_upperSemicircle_cpow_half_div :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..π, deriv (circleMap 0 R) t •
        ((circleMap 0 R t) ^ (1 / 2 : ℂ) / ((circleMap 0 R t) ^ 2 + 1))) atTop (𝓝 0) := by
  -- For `R ≥ 2`, `π R √R / (R² - 1) ≤ 2π / √R`, which tends to `0`.
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 2 * π)).div_atTop tendsto_sqrt_atTop)
  filter_upwards [eventually_ge_atTop 2] with R hR
  refine (norm_integral_upperSemicircle_cpow_half_div_le (by linarith)).trans ?_
  have hR0 : 0 < R := by linarith
  have hs : 0 < √R := Real.sqrt_pos.2 hR0
  have hss : √R * √R = R := Real.mul_self_sqrt hR0.le
  have hden : 0 < R ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ hden hs]
  nlinarith [pi_pos, mul_pos pi_pos hR0]

end Complex
