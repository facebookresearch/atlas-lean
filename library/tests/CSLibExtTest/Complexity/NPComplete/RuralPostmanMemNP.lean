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

open MetaMathlibExt.BitstringEncoding

example : ruralPostmanDec ∈ Cslib.Complexity.NP := ruralPostman_mem_NP

private def accepts (i : RuralPostmanInstance) (c : Cert) := verify (bitEncode i, bitEncode c)

-- A required edge in reverse orientation: the return trip is charged too.
private def bridge : RuralPostmanInstance := (2, [(0, 1, 2)], [(1, 0)], 4)

example : accepts bridge ([(0, 1)], (0, 4), [(1, 2)]) = true := by decide
example : accepts bridge ([(0, 1)], (0, 2), [(1, 0)]) = false := by decide
example : accepts bridge ([(0, 1)], (0, 0), []) = false := by decide
example : accepts bridge ([], (0, 4), [(1, 2)]) = false := by decide

-- Neither zero cost nor a repeated requirement precludes a tour.
example : accepts (2, [(1, 0, 0)], [(0, 1), (0, 1)], 1)
    ([(1, 0)], (1, 0), [(0, 0)]) = true := by decide

-- A stationary step needs a vertex, cannot cover a loop and still needs a positive budget.
example : accepts (1, [], [], 1) ([], (0, 0), []) = true := by decide
example : accepts (0, [], [], 1) ([], (0, 0), []) = false := by decide
example : accepts (1, [], [(0, 0)], 1) ([], (0, 0), []) = false := by decide
example : accepts (1, [], [], 0) ([], (0, 0), []) = false := by decide

-- A duplicate in reverse orientation is malformed even when no edge is required.
example : accepts (2, [(0, 1, 0), (1, 0, 0)], [], 1)
    ([(0, 1), (1, 0)], (1, 0), []) = false := by decide

example : verify ([true], []) = false := by decide
example : verify (bitEncode bridge, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
