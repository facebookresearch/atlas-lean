/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KeyThinningCollisionNoise
import Mathlib.Tactic

/-! # Thinned collision pair counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary collisions, pp. 66–67. Vadhan discusses collisions in static hash tables. The thinning experiment on resident keys and its noise formula are proved here. -/

open MathlibExt.Combinatorics.KeyThinningCollisionNoise
namespace KeyThinningCollisionNoiseTest
-- Removing the common key eliminates both collisions simultaneously.
private def P : Finset (Finset (Fin 3)) := {{0,1},{0,2}}
example : observed P {1,2}=0 ∧ observed P {0,1}=1 := by decide +kernel
end KeyThinningCollisionNoiseTest
