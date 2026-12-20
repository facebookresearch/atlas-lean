/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ChoiceTableStashDeficiency
import Mathlib.Tactic

/-! # Overflow capacity in choice dictionaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67; §4.1.1, Definition 4.1, p. 81. Vadhan analyzes a collision-free dictionary and gives a neighborhood expansion definition. The exact stash size for arbitrary key choices follows here from the finite marriage theorem. -/

open MathlibExt.Combinatorics.ChoiceTableStashDeficiency Finset
namespace ChoiceTableStashDeficiencyTest
-- The full four-key neighborhood has three slots (deficiency one), but the three keys
-- sharing the first slot have deficiency two. Checking the whole key set is insufficient.
private def A (i : Fin 4) : Finset (Fin 3) := if i=3 then {1,2} else {0}
example : shortage A univ = 1 ∧ shortage A {0,1,2} = 2 := by decide +kernel
end ChoiceTableStashDeficiencyTest
