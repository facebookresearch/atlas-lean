/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairConfinementWalkFibers
import Mathlib.Tactic

/-! # Identification from pair confinement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, random-walk transitions, p. 36. Vadhan describes transitions of a directed walk. The region-specific confinement measurements and their complete ambiguity are proved here. -/

namespace PairConfinementWalkFibersTest
open MathlibExt.Probability.PairConfinementWalkFibers
example (a : ℝ) : live (fun i j : Bool ↦ if i=j then a else 1-a) true false 2=(1,1) := by
  simp [live]
end PairConfinementWalkFibersTest
