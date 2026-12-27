/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.OptimalHarnackBounds

open MathlibExt.Analysis.AMR22Problem3027Wanted
open WantedExt.Analysis.OptimalHarnackBoundsWanted

-- The point p + 1 is on the boundary of the smaller disc, not in its interior.
example (u : ℂ → ℝ) (p : ℂ)
    (hu : IsHarmonicOn (Metric.ball (Complex.orthonormalBasisOneI.repr p) 3)
      (fun x ↦ u (Complex.orthonormalBasisOneI.repr.symm x)))
    (hn : ∀ w ∈ Metric.ball p 3, 0 ≤ u w) :
    1 / 2 * u p ≤ u (p + 1) ∧ u (p + 1) ≤ 2 * u p := by
  have h := optimal_two_sided_harnack_bounds.1 u p 3 1 (by norm_num) hu hn
    (by norm_num) (by norm_num) (p + 1) (by simp)
  norm_num at h ⊢
  exact h

-- A single function attains both endpoint values on the same smaller disc.
example : let v := fun z : ℂ ↦ ((1 + z) / (1 - z)).re
    v (1 / 2) = 3 ∧ v (-(1 / 2)) = 1 / 3 := by
  have h := optimal_two_sided_harnack_bounds.2.2.2.2 (1 / 2) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num
