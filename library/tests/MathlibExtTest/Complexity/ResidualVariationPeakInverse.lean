/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ResidualVariationPeakInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example (t : ℝ) :
    let w := (1/8)*exp ((3/4)*t)
    let cv := 2*((1+w*16)/(1+w))/((1+w*4)/(1+w))^2-1
    cv≤17/8 ∧ (cv=17/8 ↔ t=log 2/(3/4)) := by
  intro w cv
  have z := (residual_variation_peak_inverse 1 4 (1/8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 t
  convert z using 3 <;> norm_num [w,cv]
