/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Clues

/-!
# Tests of clue placement
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

/-- A zero-side clue is distinct from a blank entry. -/
example : triEntry 16 [] 8 3 = 1 ∧ triEntry 16 [] 8 4 = 0 := by decide

/-- A contradictory pair of requests cannot turn into an ordinary dodecagon clue. -/
example : dodEntry [(8,4,2), (8,4,3)] 8 4 = 14 := by decide

/-- With no sets to hit, the board still has legitimate dimensions and triangle clues. -/
example : WellFormed (board (0, [])) := board_wellFormed _

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
