/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# 2-DIMENSIONAL CONSECUTIVE SETS belongs to NP: tests

The theorem in the form stated for the problem, and the verifier of its proof on the instance with
alphabet `{0, 1, 2}` and subsets `{0, 1}` and `{1, 2}` (the yes-instance of the tests of
`CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsDefs`): it accepts the certificate
of an assignment and rejects certificates that break one condition each. It also rejects a subset
with a symbol outside the alphabet. On encoded instances and certificates the verifier is the
check on the decoded ones (`verify_encode`, from `checkRaw_eq`), which `decide` runs.

On raw bit strings: the subset test and the table lookup read the values of their entries; the
distinctness test counts two codes of the same number together; and the sum test reads a code that
is not canonical by its value, once its mask, written with
`Cslib.Complexity.PolynomialEncoding.StreamScan.marks`, is read with `marks_frames`.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets
open Cslib.Complexity.PolynomialEncoding.StreamScan (marks_frames)

-- The theorem, in the form stated for the problem.
example : twoDimensionalConsecutiveSetsDec ∈ Cslib.Complexity.NP :=
  twoDimensionalConsecutiveSets_mem_NP

-- On encoded instances and certificates, the verifier of the membership proof is the check on the
-- decoded ones.
private theorem verify_encode (i : TwoDimensionalConsecutiveSetsInstance) (c : Certificate) :
    verifyOf TwoDimensionalConsecutiveSetsInstance Certificate checkRaw
      (bitEncode i, bitEncode c) = check i c := by
  simp only [verifyOf, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- The verifier of the membership proof on the instance with subsets `{0, 1}` and `{1, 2}` of the
-- alphabet `{0, 1, 2}`, and a certificate.
private abbrev verifyChain (c : List ℕ × List ℕ × List (ℕ × ℕ × List ℕ)) : Bool :=
  verifyOf TwoDimensionalConsecutiveSetsInstance Certificate checkRaw
    (bitEncode ((3, [[0, 1], [1, 2]]) : TwoDimensionalConsecutiveSetsInstance), bitEncode c)

-- The certificate of the assignment `x ↦ x`, which places `{0, 1}` in `X_0, X_1` and `{1, 2}` in
-- `X_1, X_2`, with left ends `0` and `1`.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 2, [0, 1]), (1, 3, [1, 2])]) = true := by
  rw [verifyChain, verify_encode]
  decide

-- The right end of `{0, 1}` is not its left end plus its size.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 3, [0, 1]), (1, 3, [1, 2])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- The symbol `1` is listed twice, with two values.
example : verifyChain ([0, 1, 1, 2], [0, 1, 2, 2], [(0, 2, [0, 1]), (1, 3, [1, 2])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- The symbol `2` has no value.
example : verifyChain ([0, 1, 2], [0, 1], [(0, 2, [0, 1]), (1, 3, [1, 2])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- The values `0` and `2` of `{0, 1}` do not fit between the left end `0` and the right end `2`.
example : verifyChain ([0, 1, 2], [0, 2, 1], [(0, 2, [0, 2]), (1, 3, [2, 1])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- The symbols `0` and `1` of `{0, 1}` get the same value.
example : verifyChain ([0, 1, 2], [1, 1, 2], [(1, 3, [1, 1]), (1, 3, [1, 2])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- The values listed for `{0, 1}` are not the values of its symbols.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 2, [1, 0]), (1, 3, [1, 2])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- One triple for two subsets.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 2, [0, 1])]) = false := by
  rw [verifyChain, verify_encode]
  decide

-- The symbol `2` is outside the alphabet `{0, 1}`; the rest of the certificate passes.
example : verifyOf TwoDimensionalConsecutiveSetsInstance Certificate checkRaw
    (bitEncode ((2, [[0, 2]]) : TwoDimensionalConsecutiveSetsInstance),
      bitEncode (([0, 2], [0, 1], [(0, 2, [0, 1])]) :
        List ℕ × List ℕ × List (ℕ × ℕ × List ℕ))) = false := by
  rw [verify_encode]
  decide

-- On raw bit strings: the subset `{0, 2}` is inside the alphabet `{0, 1, 2}` but not inside
-- `{0, 1}`.
example : setOkRaw (encodeNat 3) (bitEncode ([0, 2] : List ℕ)) = true := by decide

example : setOkRaw (encodeNat 2) (bitEncode ([0, 2] : List ℕ)) = false := by decide

-- On raw bit strings: the table with symbols `0, 1, 2` and values `0, 1, 2` gives `1` the value
-- `1`, and not the value `2`.
example : takesRaw (delimit (bitEncode ([0, 1, 2] : List ℕ)) ++ bitEncode ([0, 1, 2] : List ℕ))
    (encodeNat 1) (encodeNat 1) = true := by decide

example : takesRaw (delimit (bitEncode ([0, 1, 2] : List ℕ)) ++ bitEncode ([0, 1, 2] : List ℕ))
    (encodeNat 1) (encodeNat 2) = false := by decide

-- The payload `[false]` decodes to `2`, as does its canonical code `[false, true]`. On raw bit
-- strings, the distinctness test counts the two codes together, and the sum test reads `[false]`
-- as `2`: `1 + 2 = 3` and `1 + 2 ≠ 4`.
example : nodupRaw (delimit [false] ++ delimit [true]) = true := by decide

example : nodupRaw (delimit [false] ++ delimit [false, true]) = false := by decide

example : sumIs (encodeNat 3) ([[true], [false]].map delimit).flatten = true := by
  rw [sumIs, marks_frames]
  decide

example : sumIs (encodeNat 4) ([[true], [false]].map delimit).flatten = false := by
  rw [sumIs, marks_frames]
  decide

end CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
