/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SeriesCut

open MathlibExt.NumberTheory.BoundedTernary

-- At the product cutoff the corner term at (2,3) is retained.
example (f g : ArithmeticFunction ℝ) (s : ℝ) :
    series (cut f 2 * cut g 3 : ArithmeticFunction ℝ) s 6 = series f s 2 * series g s 3 := by
  rw [series_mul_exact s (fun _ h => cut_zero f h) (fun _ h => cut_zero g h)
    (Y := 2) (Z := 3) (by decide) (by decide), series_cut, series_cut]
  rfl
