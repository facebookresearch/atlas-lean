/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneFreeSymbolLineTests
import Mathlib.Tactic

/-! # Permutation lines for exact symbol-fixing extraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.4, Problem 6.11, p. 208. Vadhan asks about extraction from symbol-fixing sources. The exact line test and uniqueness of the Boolean rule in the one-free-symbol regime are derived here. -/

open MathlibExt.Probability.OneFreeSymbolLineTests Finset
namespace OneFreeSymbolLineTestsTest
-- On three Boolean positions parity changes on every line. Majority is already fixed
-- false when only its third bit is free and the other two are false.
example : ∀ S : Finset (Fin 3), ∀ i ∉ S, parityBit false (insert i S) ≠ parityBit false S := by
  decide +kernel
example : ¬∀ S : Finset (Fin 3), ∀ i ∉ S, decide (2 ≤ (insert i S).card) ≠ decide (2 ≤ S.card) := by
  decide +kernel
end OneFreeSymbolLineTestsTest
