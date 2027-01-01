/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JointPrimeProgressionsForTwoQuadraticPolynomials

open MetaMathlibExt

example : ¬{p : ℕ | p.Prime ∧ 5 < p ∧ p ≡ 7 [MOD 40] ∧
    ∃ z : ZMod p, (z ^ 2 + 2) * (z ^ 2 - 5) = 0}.Infinite := by
  have H := (joint_quadratic_root_signatures_above_progressions 40 (by decide)).2.1 7 (by decide)
  exact fun I ↦ H.mp I (by decide)
