/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LogisticSelectionAssociation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let R := fun x : ℝ => (1+x*2^2)*(1+x*3^2)/((1+x)*(1+x*(2*3)^2))
    (∀ x>0,(25:ℝ)/49≤R x) ∧ R 1=R (1/36) ∧ R 1≠R (1/6) := by
  intro R; have z := logistic_selection_association (1/2) (1/2) 2 3 (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)
  refine ⟨fun x px => ?_,?_,?_⟩
  · convert (z.1 x px).2.2.1 using 1; norm_num
  · exact (z.2 1 zero_lt_one (1/36) (by norm_num)).mpr (Or.inr (by norm_num))
  · norm_num [R]
