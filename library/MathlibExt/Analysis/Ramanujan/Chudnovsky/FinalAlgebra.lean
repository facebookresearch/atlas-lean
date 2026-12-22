/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The final real algebra

If `e₄, e₆ > 0`, `e₆² = e₄³ (1 + 1728/640320³)` and `e₂ = s₂ e₆/e₄ + 6/(π√163)` with
`s₂ = 1 - 6·13591409/545140134`, then
`12/640320^{3/2} (13591409 √e₄ + 545140134 √e₄ (e₂e₄ - e₆)/(6e₆)) = 1/π`. The `s₂` terms cancel
the constant `13591409`, and `640320³ + 1728 = 163 · 40133016²`, `12 · 545140134 = 163 · 40133016`
turn the remaining term into `640320^{3/2}/(12π)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open scoped Real

/-- **The final algebraic step.** Let $e_4, e_6 > 0$ with
$e_6^2 = e_4^3\,(1 + 1728/640320^3)$ and
$e_2 = s_2 e_6/e_4 + 6/(\pi\sqrt{163})$, where $s_2 = 1 - 6 \cdot 13591409/545140134$. Then
$\frac{12}{640320^{3/2}}\bigl(13591409\sqrt{e_4}
  + 545140134\sqrt{e_4}\,(e_2 e_4 - e_6)/(6 e_6)\bigr) = 1/\pi$. -/
theorem final_algebra (e2 e4 e6 : ℝ) (h4 : 0 < e4) (h6 : 0 < e6)
    (h46 : e6 ^ 2 = e4 ^ 3 * (1 + 1728 / 640320 ^ 3))
    (h2 : e2 = (1 - 6 * 13591409 / 545140134) * e6 / e4 + 6 / (π * √163)) :
    12 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
        (13591409 * √e4 + 545140134 * (√e4 * (e2 * e4 - e6) / (6 * e6))) = π⁻¹ := by
  set K : ℝ := (640320 : ℝ) ^ (3 / 2 : ℝ) with hKdef
  set r : ℝ := √e4
  set s : ℝ := √163
  have hr : 0 < r := Real.sqrt_pos.2 h4
  have hr2 : r ^ 2 = e4 := Real.sq_sqrt h4.le
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 163 := Real.sq_sqrt (by norm_num)
  have hK : 0 < K := by positivity
  have hK2 : K ^ 2 = 640320 ^ 3 := by
    rw [hKdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  -- `e₆ K = r³ √163 · 40133016`: both sides are positive with equal squares.
  have he6 : e6 * K = r ^ 3 * s * 40133016 := by
    have hsq : (e6 * K) ^ 2 = (r ^ 3 * s * 40133016) ^ 2 := by
      have : (r ^ 3 * s * 40133016) ^ 2 = (r ^ 2) ^ 3 * s ^ 2 * 40133016 ^ 2 := by ring
      rw [mul_pow, h46, hK2, this, hr2, hs2]
      ring
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  subst h2
  rw [← hr2]
  field_simp
  linear_combination (-6 * s) * he6 - 240798096 * r ^ 3 * hs2

end MathlibExt.Analysis.Ramanujan.Chudnovsky
