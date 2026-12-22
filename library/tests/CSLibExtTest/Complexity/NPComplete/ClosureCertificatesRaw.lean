/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw

/-!
# Tests for attribute-closure certificates on raw bit strings

The dependencies `F = {01 → 2, 2 → 3}` on the names `0, 1, 2, 3`, the base `X = 01` and the claim
`C = (2, 0), (3, 1)`: the name `2` follows from `X` with rank `0` and `3` from `2` with rank `1`.
* On decoded lists: `claimed`, `rankedStep` (also with a rank that is too small) and
  `keepsClaimClosed` (also for a dependency that leaves the claim).
* On encodings: membership of a binary name in a list (also of a non-canonical numeral, and in a
  bit string that is not a list), a dependency on names below `3` and one naming `3`, a claimed and
  an unclaimed name, a ranked step and a step whose rank is too small, and a dependency that keeps
  the claim closed and one that leaves it.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClosureCertificatesRaw

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw

example : claimed [0, 1] [(2, 0), (3, 1)] 3 = true := by decide
example : claimed [0, 1] [(2, 0)] 3 = false := by decide

example : rankedStep [([0, 1], [2]), ([2], [3])] [0, 1] [(2, 0), (3, 1)] (3, 1) = true := by
  decide

-- With rank `0`, the name `3` would need `2` with a rank below `0`.
example : rankedStep [([0, 1], [2]), ([2], [3])] [0, 1] [(2, 0), (3, 1)] (3, 0) = false := by
  decide

-- The claim `(01, (2, 0))` claims `2` but not `3`, so `2 → 3` leaves it; `3 → 0` does not.
example : keepsClaimClosed [0, 1] [(2, 0)] ([2], [3]) = false := by decide
example : keepsClaimClosed [0, 1] [(2, 0)] ([3], [0]) = true := by decide

example : natMemRaw (bitEncode ([1, 2, 3] : List ℕ)) (bitEncode (2 : ℕ)) = true := by decide
example : natMemRaw (bitEncode ([1, 2, 3] : List ℕ)) (bitEncode (4 : ℕ)) = false := by decide
-- `[false]` is a non-canonical binary numeral of value `2`.
example : natMemRaw (bitEncode ([1, 2, 3] : List ℕ)) [false] = true := by decide

-- `[true]` is not a list of complete frames.
example : natMemRaw [true] (bitEncode (2 : ℕ)) = false := by decide

example : fdBelowRaw (bitEncode (3 : ℕ)) (bitEncode (([0, 1], [2]) : List ℕ × List ℕ)) = true := by
  decide
example : fdBelowRaw (bitEncode (3 : ℕ)) (bitEncode (([0, 3], [2]) : List ℕ × List ℕ)) = false := by
  decide

example : claimedRaw (delimit (bitEncode ([0, 1] : List ℕ)) ++ bitEncode ([(2, 0)] : List (ℕ × ℕ)))
    (bitEncode (2 : ℕ)) = true := by decide
example : claimedRaw (delimit (bitEncode ([0, 1] : List ℕ)) ++ bitEncode ([(2, 0)] : List (ℕ × ℕ)))
    (bitEncode (3 : ℕ)) = false := by decide

-- The ranked step `(1, 0)` from `0 → 1` on the base `0`.
example : rankedStepRaw (delimit (bitEncode ([([0], [1])] : List (List ℕ × List ℕ))) ++
    (delimit (bitEncode ([0] : List ℕ)) ++ bitEncode ([(1, 0)] : List (ℕ × ℕ))))
    (bitEncode ((1, 0) : ℕ × ℕ)) = true := by decide

-- The step `(2, 0)` from `1 → 2` would need `1` with a rank below `0`.
example : rankedStepRaw (delimit (bitEncode ([([1], [2])] : List (List ℕ × List ℕ))) ++
    (delimit (bitEncode ([0] : List ℕ)) ++ bitEncode ([(1, 0), (2, 0)] : List (ℕ × ℕ))))
    (bitEncode ((2, 0) : ℕ × ℕ)) = false := by decide

-- `1 → 2` keeps the claim `(01, (2, 0))` closed; `2 → 3` leaves it.
example : keepsClaimClosedRaw (delimit (bitEncode ([0, 1] : List ℕ)) ++
    bitEncode ([(2, 0)] : List (ℕ × ℕ))) (bitEncode (([1], [2]) : List ℕ × List ℕ)) = true := by
  decide

example : keepsClaimClosedRaw (delimit (bitEncode ([0, 1] : List ℕ)) ++
    bitEncode ([(2, 0)] : List (ℕ × ℕ))) (bitEncode (([2], [3]) : List ℕ × List ℕ)) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.ClosureCertificatesRaw
