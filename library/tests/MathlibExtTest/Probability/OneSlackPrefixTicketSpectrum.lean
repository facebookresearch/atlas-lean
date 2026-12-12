/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneSlackPrefixTicketSpectrum
import Mathlib.Tactic

/-! # Integral ticket retention under next-bit constraints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.2, Definition 7.15, p. 227. Vadhan measures predictability of the next bit from a prefix. The finite integer imbalance constraints and retention spectrum are derived here. -/

namespace OneSlackPrefixTicketSpectrumTest
open MathlibExt.Probability.OneSlackPrefixTicketSpectrum
example : admits (.fork 0 (.leaf 0 1) (.leaf 0 1)) 1 := by
  apply ((spectrum _).1 1).mpr; decide
end OneSlackPrefixTicketSpectrumTest
