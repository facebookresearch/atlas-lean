/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Separation of normalized Euclidean directions

In a family of closed Euclidean balls with a common point, take that point as the
origin. If neither of two balls contains the other's center, the center vectors
`x` and `y` satisfy `0 < ‖x‖ < ‖x - y‖` and `0 < ‖y‖ < ‖x - y‖`.

These inequalities keep the two unit directions at least one unit apart in
Euclidean distance, even when the center vectors have different lengths. This
separation lets one study the directions on a single sphere when bounding the
size of the family.

## References

- [Juha Kinnunen, *Real Analysis*, Aalto University, 2026
  (§4.1, Lemma 4.4 on p. 88, its justification and Lemma 4.5 on p. 89)][kinnunen2026real].
-/

open scoped InnerProductSpace

namespace EuclideanSpace

/-- **Separation of unit directions.** For any natural number $n$, let $x,y\in\mathbb R^n$
satisfy $0 < \|x\| < \|x-y\|$ and $0 < \|y\| < \|x-y\|$ in the Euclidean norm.
Then the Euclidean distance between $x/\|x\|$ and $y/\|y\|$ is at least one.

Source: [Juha Kinnunen, *Real Analysis*, Aalto University, 2026
(§4.1, Lemma 4.4 on p. 88 and its justification on p. 89)][kinnunen2026real]. -/
public theorem one_le_norm_sub_normalized {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hxd : ‖x‖ < ‖x - y‖) (hyd : ‖y‖ < ‖x - y‖) :
    1 ≤ ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := by
  -- Use the bound by the square of the shorter length.
  have hinner : 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · have hs := mul_self_le_mul_self hy.le hyd.le
      rw [norm_sub_mul_self_real, le_add_iff_nonneg_left, sub_nonneg] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left h hx.le)
    · have hs := mul_self_le_mul_self hx.le hxd.le
      rw [norm_sub_mul_self_real, sub_add_eq_add_sub, le_sub_iff_add_le,
        add_le_add_iff_left] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right h hy.le)
  have unit (z : EuclideanSpace ℝ (Fin n)) (hz : 0 < ‖z‖) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  rw [← one_le_sq_iff₀ (norm_nonneg _), norm_sub_sq_real, unit x hx, unit y hy,
    one_pow, le_add_iff_nonneg_left, sub_nonneg, real_inner_smul_left, real_inner_smul_right,
    mul_left_comm (2 : ℝ) ‖x‖⁻¹, inv_mul_le_one₀ hx,
    mul_left_comm (2 : ℝ) ‖y‖⁻¹, inv_mul_le_iff₀' hy]
  exact hinner

end EuclideanSpace
