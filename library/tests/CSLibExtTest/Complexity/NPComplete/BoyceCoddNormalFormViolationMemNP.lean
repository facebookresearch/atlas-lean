/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP

/-!
# BOYCE-CODD NORMAL FORM VIOLATION NP membership tests

The scheme `{0, 1, 2, 3}` with the dependencies `0 → 1`, `1 → 2`, `2 → 3` violates BCNF at
`X = {1}`, whose closure is `{1, 2, 3}`. A certificate names `X`, ranks `2` (from `1 → 2`) at `0`
and `3` (from `2 → 3`) at `1`, and picks `s = 0` outside the closure and `t = 3` inside it.

* The check accepts that certificate and rejects certificates whose ranks do not increase along the
  derivation, whose claim `{1, 2}` is not closed (`2 → 3` leaves it), whose `t` lies in `X`, whose
  `s` is claimed, or whose instance names an attribute out of range.
* The verifier accepts the encoded certificate on the encoded instance, and rejects a bit string
  that is not an encoded certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation

/-- The scheme `{0, 1, 2, 3}` with the dependencies `0 → 1`, `1 → 2`, `2 → 3`. -/
private def ladder : BoyceCoddNormalFormViolationInstance :=
  (4, [([0], [1]), ([1], [2]), ([2], [3])], [0, 1, 2, 3])

example : check ladder ([1], [(2, 0), (3, 1)], 0, 3) = true := by decide

-- The rank of `3` must exceed that of `2`, which its dependency `2 → 3` uses.
example : check ladder ([1], [(2, 1), (3, 1)], 0, 3) = false := by decide

-- The claim `{1, 2}` is not closed: `2 → 3` has its left side in it and its right side outside.
example : check ladder ([1], [(2, 0)], 0, 2) = false := by decide

-- `t = 1` lies in `X`.
example : check ladder ([1], [(1, 0), (2, 0), (3, 1)], 0, 1) = false := by decide

-- `s = 3` is claimed.
example : check ladder ([1], [(2, 0), (3, 1)], 3, 2) = false := by decide

-- The dependency `0 → 4` names an attribute outside `{0, 1, 2, 3}`.
example : check (4, [([0], [4]), ([1], [2]), ([2], [3])], [0, 1, 2, 3])
    ([1], [(2, 0), (3, 1)], 0, 3) = false := by decide

example : verify (bitEncode ladder,
    bitEncode (([1], [(2, 0), (3, 1)], 0, 3) : List ℕ × List (ℕ × ℕ) × ℕ × ℕ)) = true := by
  decide +kernel

-- A lone continuation bit is a truncated certificate.
example : verify (bitEncode ladder, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP
