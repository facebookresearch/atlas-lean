/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnonymousThreeClauseDecks
import Mathlib.Tactic

/-! # Anonymous pair-union deck of three clauses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Computational Problem 2.33, p. 29. Vadhan treats approximate counting for DNF formulas. The anonymous union-size matching problem and the count of admissible overlap diagrams are derived here. -/

namespace AnonymousThreeClauseDecksTest
open MathlibExt.Combinatorics.AnonymousThreeClauseDecks

example : diagram 4 3 2 7 5 6 6 ![2,1,1,1,1,2,0] ↔ False := by unfold diagram; decide

end AnonymousThreeClauseDecksTest
