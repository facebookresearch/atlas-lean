/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.StableRoommatesWithTiesSatDecPolyManyOneRedStableRoommatesWithTies
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-! # Stable-roommates encoding checks -/

namespace CSLibExtTest.Complexity.NPComplete
namespace StableRoommatesWithTiesSatDecPolyManyOneRedStableRoommatesWithTies

open MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies
open MetaMathlibExt.BitstringEncoding

example : stableRoommatesWithTiesDec [true] = false := by
  have h : bitDecode (α := StableRoommatesWithTiesInstance) [true] = none := rfl
  simp [stableRoommatesWithTiesDec, h]


-- Mutual first choices have a stable matching on four agents.
example : stableRoommatesWithTiesDec (bitEncode
    ((4, [[0, 0, 1, 2], [0, 0, 2, 1], [2, 1, 0, 0], [1, 2, 0, 0]]) :
      StableRoommatesWithTiesInstance)) = true := by
  have h : WellFormed (4, [[0, 0, 1, 2], [0, 0, 2, 1], [2, 1, 0, 0], [1, 2, 0, 0]]) ∧
      StableRoommatesWithTiesFeasible
        (4, [[0, 0, 1, 2], [0, 0, 2, 1], [2, 1, 0, 0], [1, 2, 0, 0]]) := by
    constructor
    · unfold WellFormed
      decide
    · refine ⟨(![1, 0, 3, 2] : Fin 4 → Fin 4), ?_, ?_⟩
      · unfold Function.Involutive
        decide
      · unfold Blocks rank
        decide
  simpa [stableRoommatesWithTiesDec] using h

-- A directed cycle of strict first choices has no stable matching.
example : stableRoommatesWithTiesDec (bitEncode
    ((3, [[0, 0, 1], [1, 0, 0], [0, 1, 0]]) : StableRoommatesWithTiesInstance)) = false := by
  have h : ¬ StableRoommatesWithTiesFeasible (3, [[0, 0, 1], [1, 0, 0], [0, 1, 0]]) := by
    unfold StableRoommatesWithTiesFeasible Function.Involutive Blocks rank
    decide
  simp [stableRoommatesWithTiesDec, h]

-- Missing a rank row is rejected even though a two-agent matching exists.
example : stableRoommatesWithTiesDec (bitEncode
    ((2, [[0, 0]]) : StableRoommatesWithTiesInstance)) = false := by
  simp [stableRoommatesWithTiesDec, WellFormed]

example : Cslib.Complexity.NPHard stableRoommatesWithTiesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_stableRoommatesWithTies

end StableRoommatesWithTiesSatDecPolyManyOneRedStableRoommatesWithTies
end CSLibExtTest.Complexity.NPComplete
