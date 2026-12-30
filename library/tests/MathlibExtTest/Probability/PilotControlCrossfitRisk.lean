/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PilotControlCrossfitRisk
import Mathlib.Tactic

/-! # Risk of independently piloted control scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan estimates an oracle mean with sampled values. The separate pilot, possibly dependent control coordinates and exact penalty for random coefficients are derived here. -/

open MathlibExt.Probability.PilotControlCrossfitRisk
namespace PilotControlCrossfitRiskTest
-- Collinear controls make distinct coefficient vectors predict identically.
-- Either coefficient alone cancels the same centered response in this example.
private def c (_ : Bool) (x : Bool) : ℝ := if x then 1 else -1
example (x : Bool) : correction c (fun i ↦ if i then 1 else 0) x=
    correction c (fun i ↦ if i then 0 else 1) x := by simp [correction, c]
end PilotControlCrossfitRiskTest
