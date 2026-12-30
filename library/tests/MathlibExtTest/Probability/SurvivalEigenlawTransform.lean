/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SurvivalEigenlawTransform
import Mathlib.Tactic

/-! # Stationarity after a survival transform

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and row evolution, pp. 35–36; §4.2, staying in a vertex set, pp. 93–94. Vadhan analyzes paths staying inside a set. The homogeneous eigenfunction transform and stationary-law correspondence here are local, not an assertion of convergence to quasi-stationarity. -/

open MathlibExt.Probability.SurvivalEigenlawTransform Finset
namespace SurvivalEigenlawTransformTest
-- Each state moves to the other, but with different killing probabilities. An initial
-- law (1/3,2/3) survives a step with probability 1/2 and keeps its normalized profile.
private noncomputable def P (i j : Bool) : ℝ := if i=j then 0 else if i then 1/4 else 1
private noncomputable def a (i : Bool) : ℝ := if i then 2/3 else 1/3
private def h (i : Bool) : ℝ := if i then 1 else 2
example : live P a 2 false = 1/12 ∧ tilt P h (1/2) true false = 1 := by
  norm_num [live,P,a,tilt,h,Fintype.sum_bool]
end SurvivalEigenlawTransformTest
