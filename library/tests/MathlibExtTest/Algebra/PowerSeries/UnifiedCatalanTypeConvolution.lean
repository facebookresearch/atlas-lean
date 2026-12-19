/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.PowerSeries.UnifiedCatalanTypeConvolution

/-!
# Tests for `MathlibExt.Algebra.PowerSeries.UnifiedCatalanTypeConvolution`

Covers `MetaMathlibExt.coeff_hermiteShift_mul_trinomialNegPowSeries` with a positive nonzero
evaluation at $(k, m, n) = (1, 1, 1)$ and $\lambda = -1$, plus a genuine negative boundary test
showing that omitting the $2yt$ shift inside $H_k(x + 2yt, y)$ breaks the convolution formula.
-/

namespace MathlibExtTest.Algebra.PowerSeries.UnifiedCatalanTypeConvolution

open MetaMathlibExt _root_.PowerSeries

/-- Positive nonzero test: at $k = 1$, $m = 1$, $n = 1$, $\lambda = -1$, $x = 2$, $y = 3$, $z = 5$,
`coeff_hermiteShift_mul_trinomialNegPowSeries` yields the exact nonzero coefficient $18$ for the
first trinomial factor $(1 - t + 5t) = 1 + 4t$ and $2$ for the second $(1 - 5t + t) = 1 - 4t$.
Here $H_2(2, 3) = 10$ and $H_1(2, 3) = 2$, so $10 \cdot 1 + 2 \cdot 4 = 18$ and
$10 \cdot 1 + 2 \cdot (-4) = 2$. -/
example :
    let G : PowerSeries ℝ :=
      ((exp ℝ).subst (C (2 : ℝ) * X + C (3 : ℝ) * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) *
        kampeDeFerietHermite 2 1 (C (2 : ℝ) + C (2 * 3) * X) (C (3 : ℝ))
    coeff 1 (G * trinomialNegPowSeries (-1) 1 (1 : ℕ) 5 1) = 18 ∧
      coeff 1 (G * trinomialNegPowSeries (-1) 1 ((1 : ℕ) * 5) 1 1) = 2 := by
  have h := coeff_hermiteShift_mul_trinomialNegPowSeries 1 1 1 (-1) 2 3 5
  have h1 : trinomialNegPowSeries (-1) 1 (1 : ℕ) 5 1 =
      1 - C (1 : ℝ) * X + C (5 : ℝ) * X ^ 1 := by
    simpa using trinomialNegPowSeries_neg_one (1 : ℝ) 5 (m := 1) one_ne_zero
  have h2 : trinomialNegPowSeries (-1) 1 ((1 : ℕ) * 5) 1 1 =
      1 - C (5 : ℝ) * X + C (1 : ℝ) * X ^ 1 := by
    simpa using trinomialNegPowSeries_neg_one (5 : ℝ) 1 (m := 1) one_ne_zero
  dsimp only at h ⊢
  rw [h.1, h.2, h1, h2]
  simp [Finset.sum_range_succ, kampeDeFerietHermite]
  norm_num

/-- Genuine negative boundary test: replacing $H_k(x + 2yt, y)$ by the unshifted $H_k(x, y)$
at $k = 1$, $m = 1$, $n = 1$, $\lambda = 0$, $x = 0$, $y = 1$, $z = 0$ gives $H_1(0, 1) = 0$
(so the LHS coefficient is $0$), whereas the shifted convolution RHS evaluates to
$H_2(0, 1) / 1! \cdot 1 = 2 \ne 0$. -/
example :
    let G_unshifted : PowerSeries ℝ :=
      ((exp ℝ).subst (C (0 : ℝ) * X + C (1 : ℝ) * X ^ 2 : PowerSeries ℝ) :
        PowerSeries ℝ) * kampeDeFerietHermite 2 1 (C (0 : ℝ)) (C (1 : ℝ))
    coeff 1 (G_unshifted * trinomialNegPowSeries 0 1 (1 : ℕ) 0 1) ≠
      ∑ r ∈ Finset.range 2, kampeDeFerietHermite 2 (1 - r + 1) 0 1 /
        ((1 - r).factorial : ℝ) * coeff r (trinomialNegPowSeries 0 1 (1 : ℕ) 0 1) := by
  have h0 : trinomialNegPowSeries 0 1 (1 : ℕ) 0 1 = 1 := by
    unfold trinomialNegPowSeries
    have hsub : HasSubst (C (-(1 : ℝ) / 1) * X + C ((0 : ℝ) / 1) * X ^ 1 : PowerSeries ℝ) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    have hone : subst (C (-(1 : ℝ) / 1) * X + C ((0 : ℝ) / 1) * X ^ 1 : PowerSeries ℝ)
        (1 : PowerSeries ℝ) = 1 := by
      rw [← coe_substAlgHom hsub, map_one]
    simp only [neg_zero, Real.one_rpow, map_one, one_mul, binomialSeries_zero, Nat.cast_one]
    exact hone
  dsimp only
  rw [h0]
  simp [Finset.sum_range_succ, kampeDeFerietHermite]

end MathlibExtTest.Algebra.PowerSeries.UnifiedCatalanTypeConvolution
