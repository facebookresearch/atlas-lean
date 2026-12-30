/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HubLineSpoilProfile
import Mathlib.Tactic

/-! # Threshold failures on lines sharing a center

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5.1, Theorem 7.42 and Algorithm 7.43, pp. 245–246. Vadhan queries points along lines through a target for local correction. These quota certificates count corruption locations on distinct petals; crossing a threshold is not a claim that interpolation actually returns a wrong symbol. -/

open MathlibExt.Combinatorics.HubLineSpoilProfile
namespace HubLineSpoilProfileTest
-- The shared corruption costs one no matter how many requested lines use it.
example : 1+need true 2+need true 3=4 ∧ need false 2+need false 3=5 := by decide +kernel
end HubLineSpoilProfileTest
