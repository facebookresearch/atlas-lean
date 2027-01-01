/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HeightOneMultipleZetaMulPow

/-!
# Tests for the expansion in the order of the multiple Hurwitz zeta function

At the center we recover the ordinary Riemann zeta value. The non-real example lies
outside the disk of absolute convergence of the double series, but inside the Taylor disk.
-/

namespace MathlibExtTest.HeightOneMultipleZetaMulPow

open MetaMathlibExt Complex

/-- At order one the sum is the ordinary Riemann zeta value. -/
public theorem order_one {s : ℂ} (hs : 1 < s.re) : multipleHurwitzZeta 1 s = riemannZeta s := by
  have hpos : 0 < ‖s - 1‖ := (sub_pos.mpr hs).trans_le (by simpa using re_le_norm (s - 1))
  have h := hasSum_heightOneMultipleZeta_mul_pow (r := 1) hs (by simpa using hpos)
    (by simpa using hs)
  rw [← h.tsum_eq, tsum_eq_single 0]
  · simp only [pow_zero, mul_one, heightOneMultipleZeta_zero,
      zeta_eq_tsum_one_div_nat_add_one_cpow hs, cpow_neg, one_div]
  · intro j hj
    simp [zero_pow hj]

/-- The expansion still applies when the order is outside the smaller absolute-interchange disk. -/
public theorem off_center : (2 + 2 * I).re - 1 < ‖(1 - 3 * I / 2) - 1‖ ∧
    HasSum (fun j : ℕ => heightOneMultipleZeta (2 + 2 * I) j * (-(3 * I / 2)) ^ j)
      (multipleHurwitzZeta (1 - 3 * I / 2) (2 + 2 * I)) := by
  have hz : (1 - 3 * I / 2) - 1 = -(3 * I / 2) := by ring
  have hnorm : ‖(1 - 3 * I / 2) - 1‖ = 3 / 2 := by norm_num [hz, norm_div, norm_mul]
  have hsq : ‖(2 + 2 * I) - 1‖ ^ 2 = 5 := by norm_num [Complex.sq_norm, Complex.normSq_apply]
  refine ⟨by norm_num [hnorm], ?_⟩
  have hlt : ‖(1 - 3 * I / 2) - 1‖ < ‖(2 + 2 * I) - 1‖ := by
    rw [hnorm]
    nlinarith [norm_nonneg ((2 + 2 * I) - 1)]
  simpa only [hz] using hasSum_heightOneMultipleZeta_mul_pow
    (s := 2 + 2 * I) (r := 1 - 3 * I / 2) (by norm_num) hlt (by norm_num)

end MathlibExtTest.HeightOneMultipleZetaMulPow
