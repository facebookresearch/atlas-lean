/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuarticNoiseCriterion
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {R : Type} [Fintype R] [Nonempty R] (X : R → ℝ) (z : (𝔼 i, X i) = 0)
    (u : (𝔼 i, X i ^ 2) = 1) (s : (𝔼 i, X i ^ 3) = 0) (t : (𝔼 i, X i ^ 4) ≤ 16) :
    ∀ a b : ℝ, (𝔼 i, (a+(1/2)*b*X i)^4) ≤ (a^2+b^2)^2 := by
  apply ((quartic_noise_criterion X z u (1/2)).2 s).mpr
  constructor <;> norm_num; linarith
