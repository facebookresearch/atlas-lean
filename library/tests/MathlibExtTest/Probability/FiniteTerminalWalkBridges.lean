/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteTerminalWalkBridges
import Mathlib.Tactic

/-! # Conditioned transitions along a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and row transition matrices, pp. 35–36. Vadhan describes one-step row evolution and a hitting-time quantile. The terminal reweighting, finite bridge and treatment of null histories are derived here. -/

open MathlibExt.Probability.FiniteTerminalWalkBridges Finset
namespace FiniteTerminalWalkBridgesTest
-- A two-step bridge from false to true: true is absorbing, while false waits with chance
-- 1/2. Conditional on ending true the first jump has chance 2/3 rather than 1/2.
private noncomputable def P (i j : Bool) : ℝ := if i then (if j then 1 else 0) else 1/2
private def g (i : Bool) : ℝ := if i then 1 else 0
example : back P g 2 false = 3/4 ∧ bridge P g 1 false true = 2/3 ∧
    pathMass (bridge P g) false [false,true] = 1/3 := by
  norm_num [back,bridge,pathMass,P,g,Fintype.sum_bool]
-- Conditioning on ending false from the absorbing true state is impossible; the designated
-- null-row rule stays put, with no claim of a unique conditional law on that event.
example : bridge P (fun i ↦ if i then 0 else 1) 0 true true = 1 := by
  norm_num [bridge,back,P,Fintype.sum_bool]
end FiniteTerminalWalkBridgesTest
