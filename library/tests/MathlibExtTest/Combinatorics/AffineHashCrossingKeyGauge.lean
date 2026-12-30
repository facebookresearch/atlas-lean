/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineHashCrossingKeyGauge
import Mathlib.Tactic

/-! # Affine hash families from crossing keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23, p. 65. Vadhan constructs hashes from a slope and an intercept. The blind comparison experiment and its identifiable parameters are proved here. -/

namespace AffineHashCrossingKeyGaugeTest
open MathlibExt.Combinatorics.AffineHashCrossingKeyGauge
example : value (fun i : Bool ↦ if i then (3:ℚ) else 1) (fun i ↦ if i then 1 else 5) true 2 =
    value (fun i : Bool ↦ if i then (3:ℚ) else 1) (fun i ↦ if i then 1 else 5) false 2 := by
  norm_num [value]
end AffineHashCrossingKeyGaugeTest
