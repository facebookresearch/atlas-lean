/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TrapezoidQuantileWidth
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let Q := fun r d : ℝ => if r≤d then 1-d^2 else 1+r^2-2*r*d
    (Q (1/8) (1/2)=Q (1/4) (1/2) ∧ Q (1/8) (1/4)=Q (1/4) (1/4)) ∧
      ∀ b s : ℝ,0<b → s∈Set.Ioc (0:ℝ) 1 →
        (2*Q (3/4) (1/2)=b*Q s (1/2) ∧ 2*Q (3/4) (1/4)=b*Q s (1/4)) → b=2 ∧ s=3/4 := by
  intro Q; refine ⟨by norm_num [Q],?_⟩; intro b s pb hs eq
  rcases (trapezoid_quantile_width 2 b (3/4) s (by norm_num) pb (by norm_num) hs).2.mp eq with ⟨h,same|small⟩
  · exact ⟨h.symm,same.symm⟩
  · norm_num at small
