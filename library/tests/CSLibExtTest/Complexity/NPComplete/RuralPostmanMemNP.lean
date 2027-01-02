/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RuralPostmanMemNP

/-!
# Tests of the RURAL POSTMAN verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostman

example : ruralPostmanDec ∈ Cslib.Complexity.NP := ruralPostman_mem_NP

-- A required edge in reverse orientation: the return trip is charged too.
private def bridge : RuralPostmanInstance := (2, [(0, 1, 2)], [(1, 0)], 4)

example : Pass bridge [0, 1, 0] := by decide
example : ¬Pass (2, [(0, 1, 2)], [(1, 0)], 3) [0, 1, 0] := by decide
example : ¬Pass bridge [0, 1] := by decide
example : ¬Pass bridge [0] := by decide

-- Neither zero cost nor a repeated requirement precludes a tour.
example : Pass (2, [(1, 0, 0)], [(0, 1), (0, 1)], 1) [1, 0, 1] := by decide

-- The empty walk needs a vertex, cannot cover a loop and still needs a positive budget.
example : Pass (1, [], [], 1) [0] := by decide
example : ¬Pass (0, [], [], 1) [0] := by decide
example : ¬Pass (0, [], [], 1) [] := by decide
example : ¬Pass (1, [], [(0, 0)], 1) [0] := by decide
example : ¬Pass (1, [], [], 0) [0] := by decide

-- Every step must use a listed edge; a stationary step does not.
example : ¬Pass (3, [(0, 1, 0)], [], 1) [0, 2, 0] := by decide
example : ¬Pass (1, [], [], 1) [0, 0] := by decide

-- A duplicate in reverse orientation is malformed even when no edge is required.
example : ¬Pass (2, [(0, 1, 0), (1, 0, 0)], [], 1) [1] := by decide

example : ruralPostmanDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
