/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete

/-!
# Tests for MAX-3SAT being MAXSNP-complete

Tests included in this file:
- `max_three_sat_maxsnp_complete` witnesses a `MAXSNPProblem` with value `max3SATVal` in `APX`
  that is `L`-reduction-hard for `MAXSNPProblem`.
- Boundary evaluations of `max3SATVal`: valid 3CNF formula under satisfying and partial
  assignments, a missing assignment bit, empty formula, empty clause, clause with 4 literals,
  out-of-range variable index, overlong assignment, malformed bitstring, and trailing-false
  padding invariance.
-/

namespace CSLibExtTest.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete

-- Main theorem witness.
example : ∃ M : MAXSNPProblem, M.val = max3SATVal ∧ MAXSNPComplete M :=
  max_three_sat_maxsnp_complete

-- Valid 3CNF instance on 2 variables: `(x0 ∨ ¬x1) ∧ (¬x0 ∨ x1 ∨ x0)`.
private def sampleFormula : Cslib.Logic.LegacyPL.CNF :=
  [[(0, true), (1, false)], [(0, false), (1, true), (0, true)]]

private def sampleInst : List Bool :=
  bitEncode ([false, false], sampleFormula)

example : max3SATVal sampleInst [true, true] = 2 := by
  decide

example : max3SATVal sampleInst [false, true] = 1 := by
  decide

-- A missing assignment bit reads as `false`.
example : max3SATVal sampleInst [false] = 2 := by
  decide

-- Trailing false bits do not change the value when length stays within `|x|`.
example : max3SATVal sampleInst [false, true, false, false] = 1 := by
  decide

-- Empty formula has value `0`.
example : max3SATVal (bitEncode ([false], ([] : Cslib.Logic.LegacyPL.CNF))) [] = 0 := by
  decide

-- An empty clause is never satisfied.
example : max3SATVal (bitEncode ([false], ([[]] : Cslib.Logic.LegacyPL.CNF))) [true] = 0 := by
  decide

-- A clause with more than 3 literals yields value `0`.
example : max3SATVal
    (bitEncode ([false, false], ([[(0, true), (0, false), (1, true), (1, false)]] :
      Cslib.Logic.LegacyPL.CNF))) [true, false] = 0 := by
  decide

-- A variable index at or above `|u|` yields value `0`.
example : max3SATVal
    (bitEncode ([false], ([[(1, false)]] : Cslib.Logic.LegacyPL.CNF))) [] = 0 := by
  decide

-- An assignment longer than `|x|` yields value `0`.
example : max3SATVal sampleInst (List.replicate (sampleInst.length + 1) true) = 0 := by
  decide

-- A malformed bitstring yields value `0`.
example : max3SATVal [true] [] = 0 := by
  decide

end CSLibExtTest.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete
