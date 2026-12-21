/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OpposedTiltBandPrice
import Mathlib.Tactic

/-! # Joint odds price for opposite tilts of separated score bands

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses tail inequalities for independent observations. The two-sided reweighting comparison with unknown common mean is derived here. -/

namespace OpposedTiltBandPriceTest
open Real Finset

-- The two endpoint splits attain the same price at every positive tilt size.
example (a b : ℝ) : ((exp a+exp (-a))/2)*((exp (-a)+exp a)/2)*(cosh b)^2 =
    ((exp b+exp (-b))/2)*((exp (-b)+exp b)/2)*(cosh a)^2 := by
  rw [cosh_eq,cosh_eq]; ring

end OpposedTiltBandPriceTest
