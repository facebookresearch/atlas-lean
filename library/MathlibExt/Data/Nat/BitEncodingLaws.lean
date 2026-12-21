/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.BitEncoding

/-!
# Laws for big-endian bit encodings

Concatenating bit lists shifts the high part by the width of the low part.
A fixed-width encoding splits into high and low bits and depends only on the
input modulo two to the power of the width.

Copied from the bitstream and Exp-Golomb formalization of ITU-T H.264 and H.265.
-/

public section

namespace Nat

/-- The first bit weighs `2 ^ l.length` in the big-endian decoding of `b :: l`. -/
theorem ofBitsBE_cons (b : Bool) (l : List Bool) :
    Nat.ofBitsBE (b :: l) = b.toNat * 2 ^ l.length + Nat.ofBitsBE l := by
  change (BitVec.cons b (BitVec.ofBoolListBE l)).toNat = _
  rw [BitVec.toNat_cons, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofBoolListBE l).isLt,
    Nat.shiftLeft_eq]
  rfl

/-- Decoding a concatenation shifts the first value by the length of the second list. -/
theorem ofBitsBE_append (a b : List Bool) :
    Nat.ofBitsBE (a ++ b) = Nat.ofBitsBE a * 2 ^ b.length + Nat.ofBitsBE b := by
  induction a with
  | nil =>
    change Nat.ofBitsBE b = 0 * 2 ^ b.length + Nat.ofBitsBE b
    rw [Nat.zero_mul, Nat.zero_add]
  | cons x a ih =>
    rw [List.cons_append, ofBitsBE_cons, ofBitsBE_cons, ih, List.length_append, Nat.pow_add,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The `a + b`-bit encoding splits into the high `a` bits and the low `b` bits. -/
theorem toBitsBE_add (a b n : Nat) :
    Nat.toBitsBE (a + b) n = Nat.toBitsBE a (n >>> b) ++ Nat.toBitsBE b n := by
  apply List.ext_getElem (by simp only [List.length_append, Nat.length_toBitsBE])
  intro i h1 h2
  rw [Nat.length_toBitsBE] at h1
  rw [Nat.getElem_toBitsBE]
  by_cases hi : i < a
  · rw [List.getElem_append_left (by rw [Nat.length_toBitsBE]; exact hi), Nat.getElem_toBitsBE,
      Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [List.getElem_append_right (by rw [Nat.length_toBitsBE]; omega), Nat.getElem_toBitsBE]
    congr 1
    simp only [Nat.length_toBitsBE]
    omega

/-- Encoding at width `b` uses only the residue modulo `2 ^ b`. -/
theorem toBitsBE_mod (b n : Nat) : Nat.toBitsBE b (n % 2 ^ b) = Nat.toBitsBE b n := by
  conv =>
    rhs
    rw [← Nat.toBitsBE_ofBitsBE (Nat.toBitsBE b n)]
  rw [Nat.ofBitsBE_toBitsBE, Nat.length_toBitsBE]

end Nat
