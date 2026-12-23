/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OnePushBroadcastDispersion
import Mathlib.Tactic

/-! # Dispersion of one push per sender

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definition 4.3 and random neighbor choices, p. 82. Vadhan defines vertex expansion and considers independent neighbor choices in a random bipartite graph. The heterogeneous broadcast calculation is proved here. -/

open MathlibExt.Combinatorics.OnePushBroadcastDispersion
namespace OnePushBroadcastDispersionTest
-- One fair sender cannot hit two distinct targets at once. Both assignments have mass 1/2.
example (x : Unit → Bool) : mass (fun _ _ ↦ (1/2:ℝ)) x=1/2 := by norm_num [mass]
end OnePushBroadcastDispersionTest
