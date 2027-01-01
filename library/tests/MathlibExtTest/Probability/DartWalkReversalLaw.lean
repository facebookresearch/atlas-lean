/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DartWalkReversalLaw
import Mathlib.Tactic

/-! # Stationary flow for a nonbacktracking dart walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definitions 2.48 and 2.50, pp. 35–37. Vadhan defines ordinary finite walks and analyzes regular transition matrices. The irregular dart kernel excluding the reverse edge, its reversal symmetry and its unit row and column sums are derived here. -/

open MathlibExt.Probability.DartWalkReversalLaw Finset
namespace DartWalkReversalLawTest
-- Two darts at vertex false and four at true. Swapping darts 0 and 2 crosses vertices.
-- After that crossing there are three legal continuations; after the reverse there is one.
private def tailV (i : Fin 6) : Bool := decide (2 ≤ i.val)
private def rev : Equiv.Perm (Fin 6) := Equiv.swap 0 2
example : (next tailV rev 0).card = 3 ∧ (next tailV rev 2).card = 1 := by decide +kernel
end DartWalkReversalLawTest
