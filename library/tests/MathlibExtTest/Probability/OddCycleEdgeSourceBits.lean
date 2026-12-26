/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddCycleEdgeSourceBits
import Mathlib.Tactic

/-! # Strong extraction on odd-cycle edge sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines extraction and its public-seed variant. The sharp finite guarantee for this particular source family and a realizing coloring are derived here. -/

open MathlibExt.Probability.OddCycleEdgeSourceBits Finset
namespace OddCycleEdgeSourceBitsTest
-- On a five-cycle the five seeded rules each miss their own edge and no other.
example : ∀ i : Fin 5, failures (color (n := 2)) i=1 := by decide +kernel
example : color (n := 2) 3 3 = color (n := 2) 3 4 ∧
    color (n := 2) 3 4 ≠ color (n := 2) 3 0 := by decide +kernel
end OddCycleEdgeSourceBitsTest
