/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrimeAttributeNameMemNP

/-!
# PRIME ATTRIBUTE NAME NP membership tests

The tests run the certificate check `check` and the bit-string verifier `verify` of
`CSLibExt.Complexity.NPComplete.PrimeAttributeNameMemNP` on small instances, and decide one
instance with the decision problem.

* On the attributes `{0, 1, 2}` with the dependencies `0 → 1` and `1 → 0` and the queried attribute
  `2`, `check` accepts the certificate for the candidate key `{0, 2}` with the base list `[0]`, the
  pair `(1, 0)` and the pair `(0, [0, 1])`, and rejects it once that last pair is `(0, [0])`.
  `verify` accepts the encodings of this instance and of the accepted certificate.
* On the attributes `{0, 1, 2}` with the dependencies `0 → 1` and `1 → 2` and the queried attribute
  `0`, `check` accepts the certificate with the base list `[0]`, the pairs `(1, 0)` and `(2, 1)` and
  no pairs of names and lists, and rejects it once the pairs are `(1, 1)` and `(2, 1)`.
* The decision problem rejects the encoding of the instance on `{0, 1}` with the dependency `0 → 1`
  and the queried attribute `1`, which lies in no candidate key. This instance is copied from the
  tests of `CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

open MetaMathlibExt.BitstringEncoding

-- Three attributes with `0 → 1` and `1 → 0`; the queried attribute `2` lies on no side.
private def twoWay : PrimeAttributeNameInstance := (3, [([0], [1]), ([1], [0])], 2)

-- The key `{0, 2}`: the base list `[0]`, the rank `0` for `1`, and for `0` the list `[0, 1]`, the
-- complement of the closed set `{2}`.
private def twoWayCert : Certificate := ([0], [(1, 0)], [(0, [0, 1])])

example : check twoWay twoWayCert = true := by decide

-- With `[0]` as the list paired with `0`, the dependency `1 → 0` has no name of its left side in
-- the list and a name of its right side in it.
example : check twoWay ([0], [(1, 0)], [(0, [0])]) = false := by decide

-- On the encodings, the raw check gives the value of `check`, so `verify` accepts.
example : verify (bitEncode twoWay, bitEncode twoWayCert) = true := by
  have h : checkRaw (bitEncode twoWay) (bitEncode twoWayCert) = true :=
    (checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)).trans (by decide)
  simpa [verify] using h

-- The chain `0 → 1 → 2` on three attributes, queried at `0`.
private def chainOfThree : PrimeAttributeNameInstance := (3, [([0], [1]), ([1], [2])], 0)

example : check chainOfThree ([0], [(1, 0), (2, 1)], []) = true := by decide

-- With the rank `1` for both `1` and `2`, the pair for `2` has no dependency whose left-side names
-- are base names or carry a smaller rank.
example : check chainOfThree ([0], [(1, 1), (2, 1)], []) = false := by decide

example : primeAttributeNameDec
    (bitEncode ((2, [([0], [1])], 1) : PrimeAttributeNameInstance)) = false := by
  simp only [primeAttributeNameDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  intro _
  unfold PrimeAttributeNameFeasible
  decide

end MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName
