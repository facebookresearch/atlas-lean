/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.BitEncoding

/-!
# Octet lists and big-endian bit streams

Bits within an octet are ordered from most significant to least significant.
Octets keep their list order. Decoding drops a final group of fewer than eight bits.

Adapted from the octet layer of the Lean formalization of RFC 7541 §5.2.
-/

public section

namespace UInt8

/-- The eight bits of an octet, most significant first. -/
@[expose] def toBitsBE (b : UInt8) : List Bool := Nat.toBitsBE 8 b.toNat

/-- An octet uses the fixed-width big-endian encoding of its natural-number value. -/
theorem toBitsBE_eq (b : UInt8) : b.toBitsBE = Nat.toBitsBE 8 b.toNat := rfl

/-- An octet contributes exactly eight bits. -/
@[simp] theorem length_toBitsBE (b : UInt8) : b.toBitsBE.length = 8 :=
  Nat.length_toBitsBE _ _

/-- Converting a natural number to an octet keeps exactly the eight bits used by this encoding. -/
theorem toBitsBE_toUInt8 (n : Nat) : n.toUInt8.toBitsBE = Nat.toBitsBE 8 n := by
  apply List.ext_getElem (by rw [length_toBitsBE, Nat.length_toBitsBE])
  intro i _ _
  have h : 8 - 1 - i < 8 := Nat.lt_of_le_of_lt (Nat.sub_le 7 i) (by decide)
  simp only [toBitsBE_eq, Nat.getElem_toBitsBE, Nat.toUInt8, toNat_ofNat',
    Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]

/-- Re-encoding an octet read from eight big-endian bits recovers those bits. -/
theorem toBitsBE_ofBitsBE : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (Nat.ofBitsBE [b0, b1, b2, b3, b4, b5, b6, b7]).toUInt8.toBitsBE =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide +kernel

end UInt8

namespace List

/-- Concatenate the big-endian bits of each octet in list order. -/
@[expose] def octetsToBitsBE (bs : List UInt8) : List Bool := bs.flatMap UInt8.toBitsBE

/-- Decode successive groups of eight bits, most significant first within each group.
A final group of fewer than eight bits is dropped. -/
@[expose] def bitsToOctetsBE : List Bool → List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (Nat.ofBitsBE [b0, b1, b2, b3, b4, b5, b6, b7]).toUInt8 :: bitsToOctetsBE rest
  | _ => []

/-- The empty list of octets has no bits. -/
@[simp] theorem octetsToBitsBE_nil : octetsToBitsBE [] = [] := rfl

/-- A leading octet contributes its own eight bits before the remaining octets. -/
theorem octetsToBitsBE_cons (b : UInt8) (bs : List UInt8) :
    (b :: bs).octetsToBitsBE = b.toBitsBE ++ bs.octetsToBitsBE :=
  List.flatMap_cons

/-- Encoding concatenated octet lists concatenates their bit lists. -/
theorem octetsToBitsBE_append (xs ys : List UInt8) :
    (xs ++ ys).octetsToBitsBE = xs.octetsToBitsBE ++ ys.octetsToBitsBE :=
  List.flatMap_append

/-- Encoding an octet list gives eight bits per octet. -/
@[simp] theorem length_octetsToBitsBE (bs : List UInt8) :
    bs.octetsToBitsBE.length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [octetsToBitsBE_cons, List.length_append, UInt8.length_toBitsBE, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Decode the first eight bits as one octet and continue with the remaining bits. -/
theorem bitsToOctetsBE_cons (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (rest : List Bool) :
    (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).bitsToOctetsBE =
      (Nat.ofBitsBE [b0, b1, b2, b3, b4, b5, b6, b7]).toUInt8 :: rest.bitsToOctetsBE := rfl

/-- Re-encoding a decoded bit list recovers it if its length is a multiple of eight. -/
theorem octetsToBitsBE_bitsToOctetsBE : ∀ (bits : List Bool), bits.length % 8 = 0 →
    bits.bitsToOctetsBE.octetsToBitsBE = bits
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h => by
    simp only [bitsToOctetsBE_cons, octetsToBitsBE_cons, UInt8.toBitsBE_ofBitsBE]
    simp only [List.length_cons] at h
    rw [octetsToBitsBE_bitsToOctetsBE rest (by omega)]
    rfl
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => by
    simp only [List.length_cons, List.length_nil] at h
    omega

/-- Decoding gives one octet per complete group of eight bits. -/
@[simp] theorem length_bitsToOctetsBE : ∀ (bits : List Bool),
    bits.bitsToOctetsBE.length = bits.length / 8
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => by
    simp only [bitsToOctetsBE_cons, List.length_cons, length_bitsToOctetsBE rest]
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => by simp [bitsToOctetsBE]

/-- A bit list shorter than one octet decodes to the empty list. -/
theorem bitsToOctetsBE_eq_nil_of_length_lt {bits : List Bool} (h : bits.length < 8) :
    bits.bitsToOctetsBE = [] :=
  List.length_eq_zero_iff.mp ((length_bitsToOctetsBE bits).trans (Nat.div_eq_of_lt h))

/-- Taking the first k octets before encoding is equivalent to taking the first 8 * k bits
after encoding. -/
theorem octetsToBitsBE_take : ∀ (bs : List UInt8) (k : Nat),
    (bs.take k).octetsToBitsBE = bs.octetsToBitsBE.take (8 * k)
  | [], _ => by simp only [List.take_nil, octetsToBitsBE_nil]
  | _ :: _, 0 => rfl
  | b :: bs, k + 1 => by
    rw [List.take_succ_cons, octetsToBitsBE_cons, octetsToBitsBE_cons, octetsToBitsBE_take bs k,
      show 8 * (k + 1) = b.toBitsBE.length + 8 * k by
        rw [UInt8.length_toBitsBE, Nat.mul_succ, Nat.add_comm],
      List.take_length_add_append]

/-- The eight-bit bounded inverse uses kernel computation to avoid classical choice. -/
private theorem ofBitsBE_toBitsBE_eight : ∀ n : Nat, n < 256 →
    Nat.ofBitsBE (Nat.toBitsBE 8 n) = n := by
  decide +kernel

/-- Decoding an encoded octet followed by more bits consumes that octet first. -/
theorem bitsToOctetsBE_toBitsBE_append (b : UInt8) (rest : List Bool) :
    (b.toBitsBE ++ rest).bitsToOctetsBE = b :: rest.bitsToOctetsBE := by
  change (Nat.ofBitsBE (Nat.toBitsBE 8 b.toNat)).toUInt8 :: rest.bitsToOctetsBE =
    b :: rest.bitsToOctetsBE
  rw [ofBitsBE_toBitsBE_eight _ b.toNat_lt]
  exact congrArg (· :: rest.bitsToOctetsBE) (UInt8.toNat_inj.mp
    (UInt8.toNat_ofNat_of_lt' b.toNat_lt))

/-- Decoding an encoded list of octets recovers the octets. -/
@[simp] theorem bitsToOctetsBE_octetsToBitsBE : ∀ (bs : List UInt8),
    bs.octetsToBitsBE.bitsToOctetsBE = bs
  | [] => rfl
  | b :: bs => by
    rw [octetsToBitsBE_cons, bitsToOctetsBE_toBitsBE_append, bitsToOctetsBE_octetsToBitsBE bs]

/-- Equality of the bit lists implies equality of their source octet lists. -/
theorem octetsToBitsBE_injective {xs ys : List UInt8} (h : xs.octetsToBitsBE = ys.octetsToBitsBE) :
    xs = ys := by
  rw [← bitsToOctetsBE_octetsToBitsBE xs, h, bitsToOctetsBE_octetsToBitsBE]

end List
