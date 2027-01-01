/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Evaluator

/-!
# Checking representative slots

Slot 0 and slot 1 are the same move. For the first overlap the second
letter changes. The second assertion tests rejection of a bad hint. The last
checks the weighted keys of a one-row contraction.
-/

namespace MathlibExt.NielsenLengths.Evaluator

private def table (n : ℕ) := if n = 1 then 2 else 407

example : check table 3 [((2,2),[1000000,1000000,0])] = true := by decide +kernel

example : check table 3 [((2,2),[1000000,1000000,1000000])] = false := by decide +kernel

example : run [(1,0),(-1,1)] (contraction [([1,-2],7)])
    [((7,7),[11000000,9000000])] = [(5,11),(-5,9)] := by decide +kernel

end MathlibExt.NielsenLengths.Evaluator
