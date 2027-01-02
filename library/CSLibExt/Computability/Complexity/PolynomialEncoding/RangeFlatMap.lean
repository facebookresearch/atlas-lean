/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial-time prefix truncation and increment bit-length bound

Two reusable helpers built on `FrameLoop` and `ZipXor`:

* `encodeNat_decodeNat_succ_length_le`: bounds the bit length of incrementing a decoded binary
  natural payload by at most two bits.
* `polyTakePoly`: truncates the second component of a bit-string pair to `p.eval q.1.length` bits
  in polynomial time by XORing against a polynomial-length string of false bits, extracted with
  `zipWith_xor_replicate_false` from the private `polyTrimCoins` of
  `CSLibExt.Computability.Complexity.NPHardInBPP`.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polySize)

-- Bound the bit length of incrementing a decoded binary natural payload.
public theorem encodeNat_decodeNat_succ_length_le (a : List Bool) :
    (encodeNat (decodeNat a + 1)).length ≤ a.length + 2 := by
  have h1 := length_normalizeNat_le a
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h1
  rw [BinaryNatEncoding.length_encodeNat]
  have hsz : (decodeNat a + 1).size ≤ (decodeNat a).size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (decodeNat a)
    have := Nat.two_pow_pos (decodeNat a).size; omega
  omega

-- Moved from the local `copy` step of the private `polyTrimCoins` in
-- `CSLibExt.Computability.Complexity.NPHardInBPP`.
private theorem zipWith_xor_replicate_false (m : ℕ) (r : List Bool) :
    List.zipWith xor (List.replicate m false) r = r.take m := by
  induction m generalizing r with
  | zero => simp
  | succ m ih => cases r <;> simp [List.replicate_succ, ih]

-- Truncating the second component of a bit-string pair to `p.eval q.1.length` bits is
-- polynomial-time. Extracted from the zero-XOR truncation in the private `polyTrimCoins` of
-- `CSLibExt.Computability.Complexity.NPHardInBPP`, which now uses it.
public theorem polyTakePoly (p : Polynomial ℕ) :
    IsPolyTime (fun q : List Bool × List Bool => q.2.take (p.eval q.1.length)) := by
  have hl : IsPolyTime fun s => unframeBits (firstFrame s) :=
    polyFirstFrame.comp (polyBlocks _ _ _)
  have hr : IsPolyTime fun s => unframeBits (afterFrame s) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have hz := (polyPair (hl.comp (polySize p)) hr).comp ZipXor.isPolyTime_zipWith_xor
  apply polyFromRaw hz
  rintro ⟨x, r⟩
  change List.zipWith xor (List.replicate (p.eval (unframeBits (firstFrame (delimit (bitEncode x) ++
    bitEncode r))).length) false) (unframeBits (afterFrame (delimit (bitEncode x) ++
    bitEncode r))) = _
  simp [unframeBits_encode, zipWith_xor_replicate_false]

end Cslib.Complexity.PolynomialEncoding.FrameLoop
