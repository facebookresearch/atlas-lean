/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsMemNP

/-!
# Tests for the CIRCULAR CONSECUTIVE SETS verifier

Exercise the actual bit-string checks, including a block crossing the end of the word.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircularConsecutiveSetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

-- The block `[2, 0]` occurs only across the join and reverses the input order.
example : verify (bitEncode ((3, [[0, 2]], 3) : CircularConsecutiveSetsInstance),
    bitEncode (([0, 1, 2], [([0, 1], [2, 0], [1, 2], [0, 2])]) : Certificate)) = true := by
  decide

-- An empty set needs no symbol, even over the empty alphabet.
example : verify (bitEncode ((0, [[]], 1) : CircularConsecutiveSetsInstance),
    bitEncode (([], [([], [], [], [])]) : Certificate)) = true := by
  decide

-- The doubled word matches, but the proposed sorted copy repeats a symbol.
example : verify (bitEncode ((1, [[0, 0]], 1) : CircularConsecutiveSetsInstance),
    bitEncode (([0], [([], [0, 0], [], [0, 0])]) : Certificate)) = false := by
  decide

-- The payload `[false]` decodes to `2` even though it is not the canonical encoding of `2`.
-- The certificate uses the canonical payload, so comparing raw frames would fail.
example : verify (delimit (bitEncode (3 : ℕ)) ++
    (delimit (delimit (delimit [false])) ++ bitEncode (1 : ℕ)),
    bitEncode (([2], [([], [2], [2], [2])]) : Certificate)) = true := by
  decide

-- A truncated input does not encode a pair; an empty certificate has no word field.
example : verify ([], bitEncode (([], []) : Certificate)) = false := by decide
example : verify (bitEncode ((0, [], 1) : CircularConsecutiveSetsInstance), []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.CircularConsecutiveSetsMemNP
