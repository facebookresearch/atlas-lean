/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Data.ByteCodec.Basic
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Byte codecs and base-256 digits

The structural byte codecs agree with `Nat.ofDigits` and with `Nat.digitsAppend` after
reducing the input modulo `256 ^ k`. Mathlib's `Nat.digitsAppend` pads short inputs and
retains all digits of overflowing inputs.
-/

@[expose] public section

namespace Cslib

/-- Little-endian byte decoding is evaluation of the bytes as base-256 digits. -/
theorem ofBytesLE_eq_ofDigits (bs : List UInt8) :
    ofBytesLE bs = Nat.ofDigits 256 (bs.map UInt8.toNat) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [ofBytesLE, List.map_cons, Nat.ofDigits_cons, ih]

/-- Big-endian byte decoding evaluates the reversed list as base-256 digits. -/
theorem ofBytesBE_eq_ofDigits (bs : List UInt8) :
    ofBytesBE bs = Nat.ofDigits 256 (bs.reverse.map UInt8.toNat) := by
  rw [ofBytesBE, List.foldl_eq_foldr_reverse, Nat.ofDigits_eq_foldr, List.foldr_map]
  simp only [Nat.cast_id, Nat.mul_comm 256, Nat.add_comm (_ * 256)]

private theorem toNat_lt_of_mem_map {bs : List UInt8} {d : Nat}
    (hd : d ∈ bs.map UInt8.toNat) : d < 256 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
  exact b.toNat_lt

/-- Concatenating little-endian byte lists shifts the value of the second list. -/
theorem ofBytesLE_append (xs ys : List UInt8) :
    ofBytesLE (xs ++ ys) = ofBytesLE xs + 256 ^ xs.length * ofBytesLE ys := by
  simp only [ofBytesLE_eq_ofDigits, List.map_append, Nat.ofDigits_append, List.length_map]

/-- Concatenating big-endian byte lists shifts the value of the first list. -/
theorem ofBytesBE_append (xs ys : List UInt8) :
    ofBytesBE (xs ++ ys) = ofBytesBE xs * 256 ^ ys.length + ofBytesBE ys := by
  simp only [ofBytesBE_eq_ofDigits, List.reverse_append, List.map_append, Nat.ofDigits_append,
    List.length_map, List.length_reverse, Nat.add_comm, Nat.mul_comm]

/-- A little-endian list of `k` bytes decodes to a value below `256 ^ k`. -/
theorem ofBytesLE_lt (bs : List UInt8) : ofBytesLE bs < 256 ^ bs.length := by
  simpa only [ofBytesLE_eq_ofDigits, List.length_map] using
    (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 256)
      (fun _ hd => toNat_lt_of_mem_map (bs := bs) hd))

/-- A big-endian list of `k` bytes decodes to a value below `256 ^ k`. -/
theorem ofBytesBE_lt (bs : List UInt8) : ofBytesBE bs < 256 ^ bs.length := by
  simpa only [ofBytesBE_eq_ofDigits, ← ofBytesLE_eq_ofDigits, List.length_reverse] using
    ofBytesLE_lt bs.reverse

/-- Equal-length byte lists with equal little-endian values are equal. -/
theorem ofBytesLE_inj {xs ys : List UInt8} (hlen : xs.length = ys.length)
    (h : ofBytesLE xs = ofBytesLE ys) : xs = ys := by
  apply (List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp)).mp
  exact Nat.ofDigits_inj_of_len_eq (by decide)
    (by simpa only [List.length_map] using hlen)
    (fun _ hd => toNat_lt_of_mem_map hd)
    (fun _ hd => toNat_lt_of_mem_map hd)
    (by simpa only [ofBytesLE_eq_ofDigits] using h)

/-- Equal-length byte lists with equal big-endian values are equal. -/
theorem ofBytesBE_inj {xs ys : List UInt8} (hlen : xs.length = ys.length)
    (h : ofBytesBE xs = ofBytesBE ys) : xs = ys := by
  apply List.reverse_inj.mp
  exact ofBytesLE_inj (by simpa only [List.length_reverse] using hlen)
    (by simpa only [ofBytesLE_eq_ofDigits, ← ofBytesBE_eq_ofDigits] using h)

/-- Encoding the little-endian value of a byte list at its original width recovers that list. -/
theorem toBytesLE_ofBytesLE (bs : List UInt8) : toBytesLE bs.length (ofBytesLE bs) = bs :=
  ofBytesLE_inj (length_toBytesLE _ _) (ofBytesLE_toBytesLE_of_lt (ofBytesLE_lt bs))

/-- Encoding the big-endian value of a byte list at its original width recovers that list. -/
theorem toBytesBE_ofBytesBE (bs : List UInt8) : toBytesBE bs.length (ofBytesBE bs) = bs :=
  ofBytesBE_inj (length_toBytesBE _ _) (ofBytesBE_toBytesBE_of_lt (ofBytesBE_lt bs))

/-- Little-endian encoding gives Mathlib's padded base-256 digits of the truncated value. -/
theorem map_toNat_toBytesLE (k n : Nat) :
    (toBytesLE k n).map UInt8.toNat = Nat.digitsAppend 256 k (n % 256 ^ k) := by
  have hinv := (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 256) k).1
  have hmem : ((toBytesLE k n).map UInt8.toNat) ∈
      {ds : List Nat | ds.length = k ∧ ∀ d ∈ ds, d < 256} :=
    ⟨by simp only [List.length_map, length_toBytesLE], fun _ hd => toNat_lt_of_mem_map hd⟩
  simpa only [← ofBytesLE_eq_ofDigits, ofBytesLE_toBytesLE] using (hinv hmem).symm

/-- The big-endian encoding is the reverse of the little-endian encoding. -/
theorem toBytesBE_eq_reverse_toBytesLE (k n : Nat) :
    toBytesBE k n = (toBytesLE k n).reverse := by
  apply ofBytesBE_inj
  · rw [List.length_reverse, length_toBytesBE, length_toBytesLE]
  · rw [ofBytesBE_toBytesBE, ofBytesBE_eq_ofDigits, List.reverse_reverse,
      ← ofBytesLE_eq_ofDigits, ofBytesLE_toBytesLE]

/-- Reversing the big-endian encoding gives Mathlib's padded digits of the truncated value. -/
theorem map_toNat_reverse_toBytesBE (k n : Nat) :
    (toBytesBE k n).reverse.map UInt8.toNat = Nat.digitsAppend 256 k (n % 256 ^ k) := by
  rw [toBytesBE_eq_reverse_toBytesLE, List.reverse_reverse, map_toNat_toBytesLE]

end Cslib
