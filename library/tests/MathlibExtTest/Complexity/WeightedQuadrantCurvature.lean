/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeightedQuadrantCurvature
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory Real

-- Asymmetric marginals `u = 1/2`, `v = 3/4` with `r = 1/2`: both mixed derivatives have the
-- coefficient `m`, the weighted form vanishes on the null direction `(1, h)` and is strictly
-- negative on the direction `(1, 0)`.
example :
    let μ := gaussianReal 0 1
    let Q := cdfQuantile μ
    let g := gaussianPDFReal 0 1
    let s := sqrt (1 - (1 / 2 : ℝ) ^ 2)
    let A := fun p q => cdf μ ((Q q - 1 / 2 * Q p) / s)
    let m := g ((Q (3 / 4) - 1 / 2 * Q (1 / 2)) / s) / (s * g (Q (3 / 4)))
    let h := g (Q (3 / 4)) / g (Q (1 / 2))
    let W := fun x y : ℝ =>
      (-(1 / 2) * m * h) * x ^ 2 + 2 * (1 / 2) * m * x * y + (-(1 / 2) * m / h) * y ^ 2
    HasDerivAt (A (1 / 2)) m (3 / 4) ∧ HasDerivAt (A (3 / 4)) m (1 / 2) ∧
      W 1 h = 0 ∧ W 1 0 < 0 := by
  intro μ Q g s A m h W
  obtain ⟨-, h2, -, h4, mp, form⟩ := weighted_quadrant_curvature (r := 1 / 2) (u := 1 / 2)
    (v := 3 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hp : 0 < h := div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
    (gaussianPDFReal_pos _ _ _ one_ne_zero)
  refine ⟨h2, h4, ?_, ?_⟩
  · exact ((form 1 h).1.trans ((form 1 h).2.mpr (mul_one h).symm))
  · have e : W 1 0 = -(1 / 2) * m * h := by simp [W]
    have mp' : 0 < m := mp
    rw [e]; nlinarith [mul_pos mp' hp]
