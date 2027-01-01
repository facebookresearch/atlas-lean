/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PenalizedRenewalDurationInverse
import Mathlib.Tactic

/-! # One-tick penalties for renewal-duration identification

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, zero-error randomized computation, pp. 20–21. Vadhan discusses expected-time zero-error algorithms. The paired discount experiment and identifiability of both attempt-duration laws are derived here. -/

namespace PenalizedRenewalDurationInverseTest
open MathlibExt.Probability.PenalizedRenewalDurationInverse
example : readout (Polynomial.X : Polynomial ℚ) (Polynomial.C (1/3)) (1/2) 1=3/4 ∧
    readout (Polynomial.X : Polynomial ℚ) (Polynomial.C (1/3)) (1/2) (1/2)=3/5 := by
  norm_num [readout]
end PenalizedRenewalDurationInverseTest
