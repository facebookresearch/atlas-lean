/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiveSignSeedLattice
import Mathlib.Tactic

/-! # Uniform seed lattice for five sign counters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, frequency-moment sign counters, p. 76. Vadhan uses four-wise independent sign counters. The finite-seed integrality test for a proposed five-sign table is derived here. -/

namespace FiveSignSeedLatticeTest
open MathlibExt.Probability.FiveSignSeedLattice

example : raw 32 2 (fun _ ↦ 1) {(0:Fin 5)}=27 ∧ raw 32 2 (fun _ ↦ 1) ∅=39 := by decide

end FiveSignSeedLatticeTest
