/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WeightedTwoCheckCosetLeaders
import Mathlib.Tactic

/-! # All cheapest positive-weight repairs for two parity checks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, parity checks and error correction, pp. 161–162. Vadhan discusses decoding with parity checks. The exact weighted leader classification for two overlapping checks is proved here. -/

namespace WeightedTwoCheckCosetLeadersTest
open MathlibExt.InformationTheory.WeightedTwoCheckCosetLeaders
example : feasible ({true} : Finset Bool) ({false} : Finset Bool) (∅ : Finset Unit) ∧
    ¬feasible ({true} : Finset Bool) (∅ : Finset Bool) (∅ : Finset Unit) := by unfold feasible; decide
end WeightedTwoCheckCosetLeadersTest
