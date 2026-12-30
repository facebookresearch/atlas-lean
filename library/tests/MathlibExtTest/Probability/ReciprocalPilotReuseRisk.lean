/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReciprocalPilotReuseRisk
import Mathlib.Tactic

/-! # Covariance from swapping pilot and evaluation roles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second-moment analysis, pp. 68–69. Vadhan estimates means by sampling and analyzes second moments of averages. The reciprocal pilot estimator and its exact risk are proved here. -/

open MathlibExt.Probability.ReciprocalPilotReuseRisk
namespace ReciprocalPilotReuseRiskTest
-- With both rules equal to a fair sign, the crossed correction is the same in either order.
private def sign (b : Bool) : ℝ := if b then 1 else -1
example (i j : Bool) : adjusted (fun _ ↦ 0) sign sign i j=adjusted (fun _ ↦ 0) sign sign j i := by
  simp [adjusted,mul_comm]
end ReciprocalPilotReuseRiskTest
