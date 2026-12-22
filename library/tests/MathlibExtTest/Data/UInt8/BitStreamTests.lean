/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.UInt8.BitStream

/-!
# Big-endian octet stream tests

These clients check the octet order, the bit order within each octet,
and truncation of a final group of fewer than eight bits.
-/

open List

example : (0 : UInt8).toBitsBE = List.replicate 8 false := by decide

example : (255 : UInt8).toBitsBE = List.replicate 8 true := by decide

example : (128 : UInt8).toBitsBE = [true, false, false, false, false, false, false, false] := by
  decide

example (b : UInt8) : b.toBitsBE = Nat.toBitsBE 8 b.toNat := UInt8.toBitsBE_eq b

example (b : UInt8) : b.toBitsBE.length = 8 := UInt8.length_toBitsBE b

example : (385 : Nat).toUInt8.toBitsBE = Nat.toBitsBE 8 385 :=
  UInt8.toBitsBE_toUInt8 385

example (a b c d e f g h : Bool) :
    (Nat.ofBitsBE [a, b, c, d, e, f, g, h]).toUInt8.toBitsBE = [a, b, c, d, e, f, g, h] :=
  UInt8.toBitsBE_ofBitsBE a b c d e f g h

example : octetsToBitsBE [] = [] := octetsToBitsBE_nil

example (b : UInt8) (bs : List UInt8) :
    (b :: bs).octetsToBitsBE = b.toBitsBE ++ bs.octetsToBitsBE := octetsToBitsBE_cons b bs

example (xs ys : List UInt8) :
    (xs ++ ys).octetsToBitsBE = xs.octetsToBitsBE ++ ys.octetsToBitsBE :=
  octetsToBitsBE_append xs ys

example : (octetsToBitsBE [128, 1]).length = 16 := length_octetsToBitsBE [128, 1]

example : octetsToBitsBE [128, 1] =
    [true, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, true] := by
  decide

example (a b c d e f g h : Bool) (r : List Bool) :
    (a :: b :: c :: d :: e :: f :: g :: h :: r).bitsToOctetsBE =
      (Nat.ofBitsBE [a, b, c, d, e, f, g, h]).toUInt8 :: r.bitsToOctetsBE :=
  bitsToOctetsBE_cons a b c d e f g h r

example : (bitsToOctetsBE [] : List UInt8) = [] := by decide

example : (List.replicate 7 true).bitsToOctetsBE = [] :=
  bitsToOctetsBE_eq_nil_of_length_lt (by decide)

example : (List.replicate 8 true).bitsToOctetsBE = [255] := by decide

example : (List.replicate 9 true).bitsToOctetsBE = [255] := by decide

example : (List.replicate 15 true).bitsToOctetsBE.length = 1 :=
  length_bitsToOctetsBE (List.replicate 15 true)

example : (List.replicate 16 true).bitsToOctetsBE.octetsToBitsBE = List.replicate 16 true :=
  octetsToBitsBE_bitsToOctetsBE _ (by decide)

example : (List.replicate 17 true).bitsToOctetsBE = [255, 255] := by decide

example : (List.replicate 9 true).bitsToOctetsBE.octetsToBitsBE ≠ List.replicate 9 true := by
  decide

example (b : UInt8) (r : List Bool) :
    (b.toBitsBE ++ r).bitsToOctetsBE = b :: r.bitsToOctetsBE :=
  bitsToOctetsBE_toBitsBE_append b r

example : (octetsToBitsBE [128, 1, 255]).bitsToOctetsBE = [128, 1, 255] :=
  bitsToOctetsBE_octetsToBitsBE [128, 1, 255]

example : (([128, 1] : List UInt8).take 3).octetsToBitsBE = (octetsToBitsBE [128, 1]).take 24 :=
  octetsToBitsBE_take [128, 1] 3

example : ((octetsToBitsBE [128, 1]).take 8).bitsToOctetsBE = [128] := by decide

example {xs ys : List UInt8} (h : xs.octetsToBitsBE = ys.octetsToBitsBE) : xs = ys :=
  octetsToBitsBE_injective h
