/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BatchedCouponClockTomography
import Mathlib.Tactic

/-! # Completion means determine random batch arrivals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, iid finite samples, p. 24; §2.4.2, hitting times, pp. 35–36. Vadhan uses iid samples and considers hitting times of a walk. The joint batch arrival model and inverse from target-wise mean times are proved here. -/

open MathlibExt.Probability.BatchedCouponClockTomography
namespace BatchedCouponClockTomographyTest
-- For a singleton target the signed contrast is just its own mean clock.
example (T : Finset Bool → ℝ) (z : T ∅=0) : contrast T {true}=T {true} := by
  have subsets : ({true} : Finset Bool).powerset={∅,{true}} := by decide
  simp [contrast,subsets,z]
end BatchedCouponClockTomographyTest
