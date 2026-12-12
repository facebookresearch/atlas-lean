/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SelectedArmUnbiasedObstruction
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example : ¬∃ a b c d : ℝ,∀ p∈Set.Ioo (0:ℝ) 1,∀ q∈Set.Ioo (0:ℝ) 1,
    (1-p)*(1-q)*a+(1-p)*q*b+p*(1-q)*c+p*q*d=p*(1-(1-p)*q)+q*((1-p)*q) := by
  rintro ⟨a,b,c,d,unbiased⟩; apply selected_arm_unbiased_obstruction 1
  let f := fun i j : ℕ => if i=0 then (if j=0 then a else b) else (if j=0 then c else d)
  refine ⟨f,fun p hp q hq => ?_⟩; norm_num [bernsteinPolynomial,Finset.sum_range_succ,f]
  linarith only [unbiased p hp q hq]
