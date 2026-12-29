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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The principal square root integrated over an upper semicircle

Along the upper semicircle `z = 3 e^{it}`, `0 ≤ t ≤ π`, from `3` to `-3`, the principal square
root is `z^{1/2} = √3 e^{it/2}`, so the integrand of the parameter integral is
`3√3 i e^{3it/2}` and `∫_C z^{1/2} dz = -2√3 (1 + i)`.

## Main results

* `Complex.integral_upperSemicircle_cpow_half`: the value of the oriented parameter integral
  `∫₀^π γ'(t) γ(t)^{1/2} dt` with `γ = circleMap 0 3`.

## Implementation notes

The power is Mathlib's principal `cpow`, `z ^ (1/2) = exp (log z / 2)`, whose argument lies in
`(-π, π]`. At the endpoint `-3`, on the cut of the principal branch, it takes `arg (-3) = π`, so
`(-3) ^ (1/2) = √3 i` is the left-hand limit of the integrand along the path; the value at one
parameter does not affect the integral in any case. On `[0, π]`,
`log (3 e^{it}) = log 3 + it` (`Complex.log_ofReal_mul`, `Complex.log_exp`), and the integral of
`e^{3it/2}` is `integral_exp_mul_complex`.

## References

* [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4) (not read;
  unverified)][poncecampuzano2019complex]
-/

open Real

public section

namespace Complex

/-- **The principal square root integrated over an upper semicircle.** Let $C$ be the upper
semicircle $z = 3e^{it}$, $0 \le t \le \pi$, traversed from $3$ to $-3$, write the oriented integral
as $\int_C g(z)\,dz = \int_0^\pi g(\gamma(t))\,\gamma'(t)\,dt$ with $\gamma(t) = 3e^{it}$, and let
$z^{1/2} = \sqrt{r}\,e^{i\theta/2}$ for $z = re^{i\theta}$, $r > 0$, be the principal square root.
Then
$$\int_C z^{1/2}\,dz = -2\sqrt{3}\,(1 + i).$$
The power is Mathlib's principal power, with argument in $(-\pi, \pi]$. The endpoint $-3$ lies on
the cut of the principal branch; there this power takes the argument $\pi$, so its value
$\sqrt{3}\,i$ is the left-hand limit of the integrand at $t = \pi$, and in any case the value at a
single parameter does not change the integral.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4, Integrals of Functions with Branch
Cuts, Example 1) (not read; unverified)][poncecampuzano2019complex]. The proof is derived here. -/
theorem integral_upperSemicircle_cpow_half :
    ∫ t in (0 : ℝ)..π, deriv (circleMap 0 3) t • (circleMap 0 3 t) ^ (1 / 2 : ℂ) =
      -2 * (Real.sqrt 3 : ℂ) * (1 + I) := by
  -- `√3 = exp (log 3 / 2)`.
  have hsqrt : (Real.sqrt 3 : ℂ) = exp ((Real.log 3 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num), ofReal_exp]
    push_cast
    ring_nf
  -- On `[0, π]`, the integrand is `3√3 i e^{3it/2}`.
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) π,
      deriv (circleMap 0 3) t • (circleMap 0 3 t) ^ (1 / 2 : ℂ) =
        3 * I * (Real.sqrt 3 : ℂ) * exp (3 / 2 * I * t) := by
    intro t ht
    rw [Set.uIcc_of_le pi_pos.le] at ht
    have hne : circleMap 0 3 t ≠ 0 := by
      rw [circleMap_zero]
      exact mul_ne_zero (by norm_num) (exp_ne_zero _)
    have hlog : log (circleMap 0 3 t) = (Real.log 3 : ℂ) + t * I := by
      rw [circleMap_zero, log_ofReal_mul (by norm_num) (exp_ne_zero _), log_exp]
      · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        linarith [pi_pos, ht.1]
      · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        exact ht.2
    have hexp : exp (t * I) * exp (((Real.log 3 : ℂ) + t * I) * (1 / 2)) =
        exp ((Real.log 3 : ℂ) / 2) * exp (3 / 2 * I * t) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [deriv_circleMap, cpow_def_of_ne_zero hne, hlog, smul_eq_mul, circleMap_zero, hsqrt,
      ofReal_ofNat]
    linear_combination (3 * I) * hexp
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (by simp : (3 / 2 * I : ℂ) ≠ 0)]
  have hend : exp (3 / 2 * I * π) = -I := by
    rw [show (3 / 2 * I * π : ℂ) = π * I + π / 2 * I by ring, exp_add, exp_pi_mul_I,
      exp_pi_div_two_mul_I]
    ring
  rw [hend, ofReal_zero, mul_zero, exp_zero]
  field_simp
  ring

end Complex
