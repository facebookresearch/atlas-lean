/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RadixSeedOutageCensus
import Mathlib.Tactic

/-! # Witness-mask census under nonuniform seed failures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.2, Definition 6.19, p. 182. Vadhan measures disperser output support. The calibrated seed-outage experiment and bounded-multiplicity reconstruction are derived here. -/

namespace RadixSeedOutageCensusTest
open MathlibExt.InformationTheory.RadixSeedOutageCensus
example : lost (1/3) [true,false,true] = 1/243 ∧
    [true,false,true].foldr (fun b n => b.toNat + 2*n) 0 = 5 := by
  constructor
  · norm_num [lost]
  · decide
end RadixSeedOutageCensusTest
