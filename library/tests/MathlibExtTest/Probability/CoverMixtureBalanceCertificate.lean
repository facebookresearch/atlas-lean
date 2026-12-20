/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoverMixtureBalanceCertificate
import Mathlib.Tactic

/-! # Balancing proposal weights for union counting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan counts DNF assignments through tagged clause occurrences. This result varies the row weights, rather than the score at fixed weights, and gives a global optimality certificate for the resulting count estimator. -/

open MathlibExt.Probability.CoverMixtureBalanceCertificate Finset
namespace CoverMixtureBalanceCertificateTest
-- Each of two disjoint rows owns a single point. Equal row weights make the reciprocal
-- score constant at two, and both row sensitivities equal four.
private def P (r i : Bool) : ℝ := if r=i then 1 else 0
example (r : Bool) : slope P (fun _ ↦ 1/2) r=4 := by
  cases r <;> norm_num [slope,density,
    MathlibExt.Probability.AlternatingPhaseStationaryLaws.send,P,Fintype.sum_bool]
end CoverMixtureBalanceCertificateTest
