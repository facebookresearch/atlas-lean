/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete

/-!
# Tests for the `#P`-completeness of the permanent

The theorem at its type, membership in `#P`, and the value of the permanent function on small
encoded matrices, well formed and malformed.
-/

@[expose] public section

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

example : SharpPComplete permFun := permanent_sharpP_complete

example : permFun ∈ SharpP := permanent_sharpP_complete.1

/-- The `2 × 2` identity matrix has permanent `1`. -/
example : permFun (bitEncode ((2 : ℕ), [1, 0, 0, 1])) = 1 := by
  simp only [permFun, bitDecode_bitEncode]
  decide

/-- The all-ones `2 × 2` matrix has permanent `2`. -/
example : permFun (bitEncode ((2 : ℕ), [1, 1, 1, 1])) = 2 := by
  simp only [permFun, bitDecode_bitEncode]
  decide

/-- The empty matrix has permanent `1`. -/
example : permFun (bitEncode ((0 : ℕ), ([] : List ℕ))) = 1 := by
  simp [permFun]

/-- An entry above `1` makes the value `0`. -/
example : permFun (bitEncode ((1 : ℕ), [2])) = 0 := by
  simp [permFun]

/-- A wrong number of entries makes the value `0`. -/
example : permFun (bitEncode ((2 : ℕ), [1, 1, 1])) = 0 := by
  simp [permFun]
