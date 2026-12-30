/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SeparationMemNP

/-!
# Tests for the sparse SEPARATION verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SeparationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete Bandwidth Separation

private def accepts (i : BandwidthInstance) (ps : List (ℕ × ℕ)) : Bool :=
  verify (bitEncode i, bitEncode ps)

-- The omitted vertex can fill the gap. Equality with the bound does not suffice.
example : accepts (3, [(0, 1)], 1) [(2, 0)] = true := by decide
example : accepts (3, [(0, 1)], 2) [(2, 0)] = false := by decide
example : accepts (3, [(0, 1)], 1) [(0, 3)] = false := by decide

-- A large binary vertex count need not appear in the certificate.
example : accepts (65536, [(0, 1)], 4) [(0, 5)] = true := by decide
example : accepts (0, [], 1) [] = true := by decide
example : accepts (3, [], 0) [] = false := by decide

-- The payload [false] decodes to 2, though its canonical spelling is [false, true].
private def shortBound := delimit (bitEncode (4 : ℕ)) ++
  (delimit (bitEncode ([(0, 1)] : List (ℕ × ℕ))) ++ [false])

example : verify (shortBound, bitEncode ([(0, 3)] : List (ℕ × ℕ))) = true := by decide
example : verify (shortBound, bitEncode ([(0, 2)] : List (ℕ × ℕ))) = false := by decide

-- Both occurrences of a vertex must agree, and distinct vertices cannot share a position.
example : accepts (5, [(0, 1), (1, 2)], 1) [(0, 4), (4, 1)] = true := by decide
example : accepts (5, [(0, 1), (1, 2)], 1) [(0, 4), (3, 1)] = false := by decide
example : accepts (5, [(0, 1), (2, 3)], 1) [(0, 4), (4, 1)] = false := by decide

-- Reversed duplicate, missing position pair, undecodable input and undecodable witness.
example : accepts (3, [(0, 1), (1, 0)], 1) [(0, 2), (2, 0)] = false := by decide
example : accepts (3, [(0, 1)], 1) [] = false := by decide
example : verify ([false], []) = false := by decide
example : verify (bitEncode ((3, [], 1) : BandwidthInstance), [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.SeparationMemNP
