/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRateSingletonFolds
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- For a sixfold rate separation the turning exposures are rational. At the lower
-- turning exposure x = 1/2 the chosen odds set the derivative of the singleton curve to zero.
open Real in
example :
    let F := fun g x : ℝ => x*exp (-x)+g*6*x*exp (-6*x)
    let g := exp (5/2)/24
    deriv (F g) (1/2)=0 := by
  intro F g
  have a := (hasDerivAt_id (1/2:ℝ)).mul ((hasDerivAt_id _).neg.exp)
  have b := ((hasDerivAt_id (1/2:ℝ)).const_mul (g*6)).mul (((hasDerivAt_id _).const_mul (-6)).exp)
  rw [show deriv (F g) (1/2)=_ from (a.add b).deriv]; dsimp only [g,id_eq,Pi.neg_apply]
  have eq : exp (5/2)*exp (-6*(1/2))=exp (-(1/2)) := by rw [←exp_add]; congr 1; ring
  linear_combination -eq/2
