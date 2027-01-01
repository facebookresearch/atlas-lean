/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuotaNeutralDonorInversionCount
import Mathlib.Tactic

/-! # Quota-neutral donor inversions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, p. 163. Vadhan permits either secret to supply a reply. The neutral interval correction and its complete switch-cut census are derived here. -/

namespace QuotaNeutralDonorInversionCountTest
open MathlibExt.InformationTheory.WeightNeutralIntervalErrors (height)

example : height (fun i ↦ decide (i%2=0)) 4 = 0 := by decide

end QuotaNeutralDonorInversionCountTest
