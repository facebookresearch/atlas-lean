/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryBinomialEquationsAtSquareRootSeven

open MetaMathlibExt PadicInt

example : ∃ x y : ℤ_[3], toZModPow 12 x = 60975 ∧ toZModPow 12 y = 393516 ∧
    (1 + x) * (1 + y) = 1 := by
  obtain ⟨_, x, y, _, _, _, _, _, hx, hy, hm, _⟩ :=
    the_two_ternary_binomial_equations_with_exponents_plus_and_minus_square_root_seven
  exact ⟨x, y, hx, hy, hm⟩
