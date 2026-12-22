/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingMemNP

/-!
# RESOURCE CONSTRAINED SCHEDULING with one resource and three processors belongs to NP: tests

The problem rejects the encoding of every instance with a number of processors other than `3` or
a number of resources other than `1`, whatever its other data. On a raw bit string that writes some
numbers in non-canonical ways, the check of the numbers of processors and of resources, computed on
the bits, passes for `3` processors and `1` resource, where the problem then answers as RESOURCE
CONSTRAINED SCHEDULING does, and fails for `4` processors.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
  (ResourceConstrainedSchedulingInstance resourceConstrainedSchedulingDec)

-- With a number of processors other than `3` or a number of resources other than `1`, the
-- problem rejects the encoding, whatever the bounds, requirements and deadline, even where
-- RESOURCE CONSTRAINED SCHEDULING accepts it.
example (m r : ℕ) (B : List ℕ) (rows : List (List ℕ)) (D : ℕ) (h : m ≠ 3 ∨ r ≠ 1) :
    threeProcessorOneResourceSchedulingDec
      (bitEncode ((m, r, B, rows, D) : ResourceConstrainedSchedulingInstance)) = false := by
  simp only [threeDec_eq, sizesCheck_of_decode (bitDecode_bitEncode _), Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  exact Or.inr h

-- One resource of bound `2`, tasks needing `1` and `2` of it, and deadline `4`, with the number of
-- processors written as the bits `p`. The bound and the second requirement, both `2`, are written
-- `[false]`, and the deadline is written `[false, false]`, instead of their canonical codes
-- `[false, true]` and `[false, false, true]`.
private def rawInput (p : List Bool) : List Bool :=
  delimit p ++ delimit (encodeNat 1) ++ delimit (delimit [false]) ++
    delimit (delimit (delimit [true]) ++ delimit (delimit [false])) ++ [false, false]

-- With three processors the raw bit string decodes to that instance, and the check, computed on
-- it, passes; so the problem answers on it as RESOURCE CONSTRAINED SCHEDULING does. With four
-- processors, written `[false, false]` rather than the canonical code `[false, false, true]`, the
-- check fails.
example : bitDecode (rawInput (encodeNat 3)) =
      some ((3, 1, [2], [[1], [2]], 4) : ResourceConstrainedSchedulingInstance) ∧
    sizesCheck (rawInput (encodeNat 3)) = true ∧
    threeProcessorOneResourceSchedulingDec (rawInput (encodeNat 3)) =
      resourceConstrainedSchedulingDec (rawInput (encodeNat 3)) ∧
    sizesCheck (rawInput [false, false]) = false := by
  have hs : sizesCheck (rawInput (encodeNat 3)) = true := by decide
  exact ⟨by decide +kernel, hs, by rw [threeDec_eq, hs, Bool.and_true], by decide⟩

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingMemNP
