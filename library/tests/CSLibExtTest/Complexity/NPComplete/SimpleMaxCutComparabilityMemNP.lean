/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutComparabilityMemNP

/-!
# Transitive orientations and cuts of a two-edge path

The middle vertex alone cuts both edges. Orienting both edges towards it works, but a
consistently directed path would require a missing shortcut.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutComparabilityMemNP

open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability
open MetaMathlibExt.BitstringEncoding

private def path := [(0, 1), (1, 2)]
private def inward := [(0, 1), (2, 1)]

example : check 3 path 2 inward path [1] = true := by decide
example : check 3 path 2 path path [1] = false := by decide
example : check 3 path 2 ((0, 2) :: path) path [1] = false := by decide
example : check 3 path 2 inward path [0] = false := by decide
example : check 3 path 2 inward [(0, 1), (0, 1)] [1] = false := by decide
example : check 3 path 0 inward [] [] = false := by decide

example : verify (bitEncode (3, path, 2), bitEncode (inward, path, [1])) = true := by
  rw [verify_eq (bitDecode_bitEncode (3, path, 2)) (bitDecode_bitEncode (inward, path, [1]))]
  decide

example : verify (bitEncode (3, path, 2), bitEncode (path, path, [1])) = false := by
  rw [verify_eq (bitDecode_bitEncode (3, path, 2)) (bitDecode_bitEncode (path, path, [1]))]
  decide

example : verify (bitEncode (3, path, 2), []) = false := by
  simp [verify, show bitDecode (α := Cert) [] = none from rfl]

-- Isolated vertices do not require additional certificate entries.
example (m : ℕ) : simpleMaxCutComparabilityDec
    (bitEncode ((m + 3, path, 2) : SimpleMaxCutComparabilityInstance)) = true := by
  simp only [simpleMaxCutComparabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply check_sound (R := inward) (T := path) (S := [1])
  simp [check, path, inward, MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.arcOk]

example : simpleMaxCutComparabilityDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutComparabilityMemNP
