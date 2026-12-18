/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.Field.AffineRatio
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for ratios of affine functions

* `(1 + 2 x) / (1 + x)` has determinant `2 · 1 - 1 · 1 = 1 > 0` and is strictly increasing on
  `[0, ∞)`.
* `(2 + x) / (1 + x)` has determinant `1 · 1 - 2 · 1 = -1 < 0` and is strictly decreasing on
  `[0, ∞)`.
* `(2 + 2 x) / (1 + x)` has determinant `0` and takes the value `2` at `0` and at `3`.
* The difference formula at `a = 1, b = 2, c = 1, d = 1, x = 1, y = 0`:
  `3 / 2 - 1 = (1 - 0) (2 - 1) / (2 · 1)`.
-/

namespace MathlibExtTest.Algebra.Order.Field.AffineRatio

open Set MathlibExt

example : StrictMonoOn (fun x : ℝ => (1 + 2 * x) / (1 + 1 * x)) (Ici 0) :=
  strictMonoOn_affineRatio (fun x hx => by simp only [mem_Ici] at hx; linarith) (by norm_num)

example : StrictAntiOn (fun x : ℝ => (2 + 1 * x) / (1 + 1 * x)) (Ici 0) :=
  strictAntiOn_affineRatio (fun x hx => by simp only [mem_Ici] at hx; linarith) (by norm_num)

example : (2 + 2 * (0 : ℝ)) / (1 + 1 * 0) = (2 + 2 * 3) / (1 + 1 * 3) :=
  affineRatio_eq_affineRatio_of_det_eq_zero (by norm_num) (by norm_num) (by norm_num)

example : (1 + 2 * (1 : ℝ)) / (1 + 1 * 1) - (1 + 2 * 0) / (1 + 1 * 0) =
    (1 - 0) * (2 * 1 - 1 * 1) / ((1 + 1 * 1) * (1 + 1 * 0)) :=
  affineRatio_sub_affineRatio _ _ _ _ _ _ (by norm_num) (by norm_num)

end MathlibExtTest.Algebra.Order.Field.AffineRatio
