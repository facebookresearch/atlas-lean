/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IrrationalTernaryFormSmallValueErdosProblem496

/-! # Reciprocal error bounds and three strictly positive coordinates -/

namespace MathlibExt.NumberTheory.IrrationalTernaryFormSmallValueErdosProblem496Wanted

example (α : ℝ) (ha : Irrational α) (hp : 0 < α) (n : ℕ) (hn : 0 < n) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      |(x : ℝ) ^ 2 + (y : ℝ) ^ 2 - (z : ℝ) ^ 2 * α| < 1 / (n : ℝ) :=
  ternaryFormSmallPositiveValue_holds α ha hp _ (one_div_pos.mpr (by exact_mod_cast hn))

end MathlibExt.NumberTheory.IrrationalTernaryFormSmallValueErdosProblem496Wanted
