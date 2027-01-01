/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LinearComplementarityMemNP

namespace MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

example : linearComplementarityDec ∈ Cslib.Complexity.NP := linearComplementarity_mem_NP

-- The one-dimensional instance with slack `2z - 1`.
private def input : LinearComplementarityInstance := (1, [[(2, 0)]], [(0, 1)])

-- `z = 1/2` makes the slack zero.
example : verify (input, (2, [(1, (0, 1))])) = true := by decide

-- `z = 1` and its slack are both positive.
example : verify (input, (2, [(2, (0, 1))])) = false := by decide

-- `z = 0` makes the slack negative.
example : verify (input, (2, [(0, (0, 1))])) = false := by decide

-- A zero denominator would make both sides of the scaled equation vanish.
example : verify (input, (0, [(0, (0, 1))])) = false := by decide

-- Replacing the copy of `q` by zero would wrongly make `z = 0` feasible.
example : verify (input, (2, [(0, (0, 0))])) = false := by decide

-- The second column is `(1, -1)`, so `z = (0, 1)` gives slack `(1, 0)`.
example : verify ((2, [[(0, 0), (1, 0)], [(0, 0), (0, 1)]], [(0, 0), (1, 0)]),
    (1, [(0, (0, 0)), (1, (1, 0))])) = true := by decide

-- A zip alone would ignore the extra column or the missing certificate entry.
example : verify ((1, [[(2, 0), (0, 0)]], [(0, 1)]), (2, [(1, (0, 1))])) = false := by decide
example : verify (input, (2, [])) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.LinearComplementarity
