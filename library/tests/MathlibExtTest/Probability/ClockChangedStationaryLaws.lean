/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClockChangedStationaryLaws
import Mathlib.Tactic

/-! # Changing holding times of a walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and the transition matrix, pp. 35–36. Vadhan inserts self-loops to regularize graph walks and describes row evolution. The state-specific stationary-mass correspondence and flow formulas are derived here. -/

open MathlibExt.Probability.ClockChangedStationaryLaws Finset
namespace ClockChangedStationaryLawsTest

-- The original walk alternates between two states. Slowing only false by a factor of three
-- makes it occupy three quarters of the time. Each directed change has flux one quarter.
private noncomputable def a (i : Bool) : ℝ := if i then 1 else 1/3
private noncomputable def P (i j : Bool) : ℝ := if i=j then 0 else 1
private noncomputable def p (_ : Bool) : ℝ := 1/2
private noncomputable def q (i : Bool) : ℝ := (p i / a i) / ∑ j, p j / a j
example : q false = 3/4 ∧ q true = 1/4 ∧ q false * hold P a false true = 1/4 := by
  norm_num [q,p,a,hold_apply,P,Fintype.sum_bool]
-- If clocks can vanish, dividing by them is not a valid law correspondence. A stopped
-- state supports a stationary point mass although neither state was absorbing originally.
example : Fixed (hold P (fun i ↦ if i then 1 else 0)) (fun i ↦ if i then 0 else 1) := by
  intro j; cases j <;> norm_num [hold_apply,P,Fintype.sum_bool]
end ClockChangedStationaryLawsTest
