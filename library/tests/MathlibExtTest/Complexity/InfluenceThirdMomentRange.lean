/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InfluenceThirdMomentRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ w p : Fin 3 → ℝ, (∀ i,0 ≤ w i) ∧ (∑ i,w i) = 1 ∧
    (∀ i,p i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i,w i*(4*p i*(1-p i))) = 1/2 ∧
    (∑ i,w i*(p i*|2*(1-p i)|^3+(1-p i)*|2*p i|^3)) = 5/8 := by
  apply (influence_third_moment_range (1/2) (5/8)).1.mpr
  norm_num
