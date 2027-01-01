/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InterpolatedFinishPoleAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Two independent exponential clocks of positive rates start together; condition on
-- which finishes first. The report is the first finish plus a fraction of the gap,
-- positive and at most one. One timer uses rates 3/2 and 2, averaging their finishes.
-- The other two use equal private rates and weight the gap differently. These three
-- *physical* models agree on every discount, not just two or three sample points.
example (t : ℝ) (pt : 0<t) :
    let raw := fun a b c : ℝ => (a+b)/(a+b+t)*
      (a/(a+b)*(b/(b+c*t))+b/(a+b)*(a/(a+c*t)))
    raw (3/2) 2 (1/2)=raw (3/2) (3/2) (3/8) ∧
      raw (3/2) 2 (1/2)=raw 2 2 (2/3) := by
  intro raw; dsimp only [raw]; constructor <;> field_simp <;> ring
