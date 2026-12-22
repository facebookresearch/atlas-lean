/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KidneyExchangeMemNP

/-!
# Tests for the KIDNEY EXCHANGE verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

open MetaMathlibExt BitstringEncoding Computability

example : kidneyExchangeDec ∈ Cslib.Complexity.NP := kidneyExchange_mem_NP

-- No arcs are needed on an empty vertex set.
example : verify (bitEncode ((0, [], 3) : KidneyExchangeInstance),
    bitEncode (([], []) : Certificate)) = true := by decide

private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

-- The first returns use exactly the allowed three steps.
example : verify (bitEncode ((3, triangle, 3) : KidneyExchangeInstance),
    bitEncode ((triangle, [[1, 2], [2, 0], [0, 1]]) : Certificate)) = true := by decide

-- Twice around is still a walk but exceeds the length bound.
example : verify (bitEncode ((3, triangle, 3) : KidneyExchangeInstance),
    bitEncode ((triangle, [[1, 2, 0, 1, 2], [2, 0], [0, 1]]) : Certificate)) = false := by decide

-- Two different encodings of the same arc (0, 2) must not pass the distinctness check.
example : distinctRaw id (delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true])) = false := by decide

-- The same tail can occur in the input but not twice in the selected arcs.
example : distinctRaw id (bitEncode ([(0, 1), (0, 2)] : List (ℕ × ℕ))) = true ∧
    distinctRaw Prod.fst (bitEncode ([(0, 1), (0, 2)] : List (ℕ × ℕ))) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
