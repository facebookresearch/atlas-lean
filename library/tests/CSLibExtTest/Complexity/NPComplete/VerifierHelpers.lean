/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.VerifierHelpers
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-! # Tests for `CSLibExt.Complexity.NPComplete.VerifierHelpers` -/

namespace CSLibExtTest.Complexity.NPComplete.VerifierHelpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory MetaMathlibExt.Complexity.NPComplete
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### The decode-and-check verifier -/

-- On encodings, the verifier runs the raw check.
example : decodeVerify ℕ (List Bool) (fun x w => decide (x.length ≤ w.length))
    (bitEncode (3 : ℕ), bitEncode [true, false]) =
      decide ((bitEncode (3 : ℕ)).length ≤ (bitEncode [true, false]).length) :=
  decodeVerify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- An undecodable instance or certificate is rejected, whatever the raw check says.
example (x w : List Bool) (hx : bitDecode (α := ℕ) x = none) :
    decodeVerify ℕ ℕ (fun _ _ => true) (x, w) = false :=
  decodeVerify_of_decode_none_left hx w

example (x w : List Bool) (hw : bitDecode (α := List Bool) w = none) :
    decodeVerify ℕ (List Bool) (fun _ _ => true) (x, w) = false :=
  decodeVerify_of_decode_none_right hw x

-- With the constant check, the verifier is polynomial-time.
example : IsPolyTime (decodeVerify ℕ (List Bool) fun _ _ => true) :=
  isPolyTime_decodeVerify polyDecodable_nat (polyDecodable_list polyDecodable_bool)
    fun _ _ => polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])

/-! ### Numbers read inside frames -/

example : Cslib.Complexity.Karp.encodeSS [2, 3] 5 = delimit (encodeNat 5) ++ bitEncode [2, 3] :=
  encodeSS_eq_delimit_append _ _

/-! ### Reading back a bit list -/

example : unframeBits (bitEncode [true, false, true]) = [true, false, true] :=
  unframeBits_eq_of_bitDecode (bitDecode_bitEncode _)

end CSLibExtTest.Complexity.NPComplete.VerifierHelpers
