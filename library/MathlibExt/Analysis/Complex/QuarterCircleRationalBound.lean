/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# A quarter-circle bound for a rational integrand

On the first-quadrant arc `z = 2 e^{it}`, `0 ≤ t ≤ π/2`, from `2` to `2i`, the integrand
`1 / (z² - 1)` has modulus at most `1/3`, since `|z² - 1| ≥ |z|² - 1 = 3`, and the arc has length
`π`. Hence `|∫ dz / (z² - 1)| ≤ π / 3`.

## Main results

* `Complex.norm_integral_quarterCircle_inv_sq_sub_one_le`: the bound for the oriented parameter
  integral `∫₀^{π/2} γ'(t) / (γ(t)² - 1) dt` with `γ = circleMap 0 2`.

## Implementation notes

The integral is the parameter integral over `[0, π/2]`, in the form of Mathlib's `circleIntegral`
restricted to that interval; on the arc `z² - 1 ≠ 0`, so no junk value of the inverse is involved.
The bound follows from `intervalIntegral.norm_integral_le_of_norm_le_const`, as the integrand has
modulus at most `2 / 3`.

## References

* [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4) (not read;
  unverified)][poncecampuzano2019complex]
-/

open Real

public section

namespace Complex

/-- **Quarter-circle bound for a rational integrand.** Let $C$ be the first-quadrant arc
$z = 2e^{it}$, $0 \le t \le \pi/2$, traversed from $2$ to $2i$, and write the oriented integral as
$\int_C g(z)\,dz = \int_0^{\pi/2} g(\gamma(t))\,\gamma'(t)\,dt$ with $\gamma(t) = 2e^{it}$. Then
$$\left|\int_C \frac{dz}{z^2 - 1}\right| \le \frac{\pi}{3}.$$
On the arc $|z| = 2$, so $z^2 - 1 \ne 0$ and the integrand is defined everywhere on $C$.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 4, Complex Integration, subsection
Properties, Example 3) (not read; unverified)][poncecampuzano2019complex]. The proof is derived
here. -/
theorem norm_integral_quarterCircle_inv_sq_sub_one_le :
    ‖∫ t in (0 : ℝ)..π / 2, deriv (circleMap 0 2) t • ((circleMap 0 2 t) ^ 2 - 1)⁻¹‖ ≤ π / 3 := by
  -- On the arc, `|z² - 1| ≥ |z|² - 1 = 3`, so the integrand has modulus at most `2 / 3`.
  have hbound (t : ℝ) : ‖deriv (circleMap 0 2) t • ((circleMap 0 2 t) ^ 2 - 1)⁻¹‖ ≤ 2 / 3 := by
    have hz : ‖circleMap 0 2 t‖ = 2 := by simp [norm_circleMap_zero]
    have h3 : 3 ≤ ‖(circleMap 0 2 t) ^ 2 - 1‖ := by
      have := norm_sub_norm_le ((circleMap 0 2 t) ^ 2) 1
      rw [norm_pow, hz, norm_one] at this
      linarith
    rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one, norm_inv]
    calc |(2 : ℝ)| * ‖circleMap 0 2 t ^ 2 - 1‖⁻¹ ≤ 2 * 3⁻¹ := by
          rw [abs_of_pos two_pos]
          gcongr
      _ = 2 / 3 := by norm_num
  calc ‖∫ t in (0 : ℝ)..π / 2, deriv (circleMap 0 2) t • ((circleMap 0 2 t) ^ 2 - 1)⁻¹‖
      ≤ 2 / 3 * |π / 2 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hbound t
    _ = π / 3 := by
        rw [sub_zero, abs_of_pos (by positivity)]
        ring

end Complex
