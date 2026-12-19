/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
import all CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# 2-DIMENSIONAL CONSECUTIVE SETS belongs to NP: tests

The theorem in the form stated for the problem, and the verifier of its proof on the instance with
alphabet `{0, 1, 2}` and subsets `{0, 1}` and `{1, 2}` (the yes-instance of the tests of
`CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsDefs`): it accepts the certificate
of an assignment and rejects certificates that break one condition each. It also rejects a subset
with a symbol outside the alphabet; its distinctness test counts two codes of the same number
together, and its sum test reads a code that is not canonical by its value. The verifier writes
the ones and the mask of its sum test with `Cslib.Complexity.PolynomialEncoding.StreamScan.marks`,
so the tests import all of that module, which lets `decide` unfold it.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

-- The theorem, in the form stated for the problem.
example : twoDimensionalConsecutiveSetsDec ∈ Cslib.Complexity.NP :=
  twoDimensionalConsecutiveSets_mem_NP

-- The verifier of the membership proof on the instance with subsets `{0, 1}` and `{1, 2}` of the
-- alphabet `{0, 1, 2}`, and a certificate.
private abbrev verifyChain (c : List ℕ × List ℕ × List (ℕ × ℕ × List ℕ)) : Bool :=
  verifyOf TwoDimensionalConsecutiveSetsInstance Certificate checkRaw
    (bitEncode ((3, [[0, 1], [1, 2]]) : TwoDimensionalConsecutiveSetsInstance), bitEncode c)

-- The certificate of the assignment `x ↦ x`, which places `{0, 1}` in `X_0, X_1` and `{1, 2}` in
-- `X_1, X_2`, with left ends `0` and `1`.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 2, [0, 1]), (1, 3, [1, 2])]) = true := by
  decide

-- The right end of `{0, 1}` is not its left end plus its size.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 3, [0, 1]), (1, 3, [1, 2])]) = false := by
  decide

-- The symbol `1` is listed twice, with two values.
example : verifyChain ([0, 1, 1, 2], [0, 1, 2, 2], [(0, 2, [0, 1]), (1, 3, [1, 2])]) = false := by
  decide

-- The symbol `2` has no value.
example : verifyChain ([0, 1, 2], [0, 1], [(0, 2, [0, 1]), (1, 3, [1, 2])]) = false := by
  decide

-- The values `0` and `2` of `{0, 1}` do not fit between the left end `0` and the right end `2`.
example : verifyChain ([0, 1, 2], [0, 2, 1], [(0, 2, [0, 2]), (1, 3, [2, 1])]) = false := by
  decide

-- The symbols `0` and `1` of `{0, 1}` get the same value.
example : verifyChain ([0, 1, 2], [1, 1, 2], [(1, 3, [1, 1]), (1, 3, [1, 2])]) = false := by
  decide

-- The values listed for `{0, 1}` are not the values of its symbols.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 2, [1, 0]), (1, 3, [1, 2])]) = false := by
  decide

-- One triple for two subsets.
example : verifyChain ([0, 1, 2], [0, 1, 2], [(0, 2, [0, 1])]) = false := by
  decide

-- The symbol `2` is outside the alphabet `{0, 1}`; the rest of the certificate passes.
example : verifyOf TwoDimensionalConsecutiveSetsInstance Certificate checkRaw
    (bitEncode ((2, [[0, 2]]) : TwoDimensionalConsecutiveSetsInstance),
      bitEncode (([0, 2], [0, 1], [(0, 2, [0, 1])]) :
        List ℕ × List ℕ × List (ℕ × ℕ × List ℕ))) = false := by
  decide

-- The payload `[false]` decodes to `2`, as does its canonical code `[false, true]`; the
-- distinctness test counts the two codes together, and the sum test reads `[false]` as `2`.
example : nodupRaw (delimit [false] ++ delimit [true]) = true := by decide

example : nodupRaw (delimit [false] ++ delimit [false, true]) = false := by decide

example : sumIs (encodeNat 3) (delimit [true] ++ delimit [false]) = true := by decide

example : sumIs (encodeNat 4) (delimit [true] ++ delimit [false]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
