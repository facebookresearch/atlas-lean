/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# Fixed-width endian byte codecs

`Cslib.toBytesBE` and `Cslib.toBytesLE` encode unsigned integers as fixed-width lists of
bytes. `Cslib.ofBytesBE` and `Cslib.ofBytesLE` decode them. `Cslib.readBytesBE` reads a
fixed-width field and returns the unread suffix. The codecs, reader, and their laws
use Lean core and are available without classical choice.

The operations and laws are adapted from `Rtmp/Bytes.lean` and `Rtmp/BytesLaws.lean` in
the Adobe RTMP and AMF 0 formalization. The reader and its trailing-byte laws are adapted
from the RSocket framing formalization. The bounded offset law corresponds to the C2PA
manifest store's big-endian field reader.
-/

@[expose] public section

namespace Cslib

/-- The unsigned integer denoted by a list of bytes, most significant byte first. -/
def ofBytesBE (bs : List UInt8) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The unsigned integer denoted by a list of bytes, least significant byte first. -/
def ofBytesLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofBytesLE bs

/-- The `k` bytes of `n` modulo `256 ^ k`, most significant byte first. -/
def toBytesBE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n / 256 ^ k % 256).toUInt8 :: toBytesBE k n

/-- The `k` bytes of `n` modulo `256 ^ k`, least significant byte first. -/
def toBytesLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n % 256).toUInt8 :: toBytesLE k (n / 256)

-- Core's `Nat.mod_mul` depends on `Classical.choice`. The original choice-free proof
-- in the RTMP formalization is adapted from the WebSocket formalization's arithmetic.
private theorem mod_mul (x a b : Nat) : x % (a * b) = x % a + a * (x / a % b) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp [Nat.mod_add_div]
  have h1 := Nat.mod_add_div x a
  have h2 := Nat.mod_add_div (x / a) b
  have hlt : x % a + a * (x / a % b) < a * b := by
    have := Nat.mod_lt x ha
    have := Nat.mod_lt (x / a) hb
    have : a * (x / a % b) ≤ a * (b - 1) := Nat.mul_le_mul_left _ (by omega)
    have : a * (b - 1) + a = a * b := by
      rw [Nat.mul_sub_one]
      have := Nat.le_mul_of_pos_right a hb
      omega
    omega
  have hx : x = x % a + a * (x / a % b) + a * b * (x / a / b) := by
    conv => lhs; rw [← h1, ← h2]
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  conv => lhs; rw [hx]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A big-endian encoding contains exactly the requested number of bytes. -/
theorem length_toBytesBE (k n : Nat) : (toBytesBE k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toBytesBE, ih]

/-- A little-endian encoding contains exactly the requested number of bytes. -/
theorem length_toBytesLE (k n : Nat) : (toBytesLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toBytesLE, ih]

/-- Folding a big-endian encoding from `acc` shifts `acc` by `k` bytes and adds the encoding's value. -/
theorem foldl_toBytesBE (k n acc : Nat) :
    (toBytesBE k n).foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ k + n % 256 ^ k := by
  induction k generalizing acc with
  | zero => simp [toBytesBE, Nat.mod_one]
  | succ k ih =>
    simp only [toBytesBE, List.foldl_cons]
    rw [ih, Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide)), Nat.pow_succ]
    have hm : n % (256 ^ k * 256) = n % 256 ^ k + 256 ^ k * (n / 256 ^ k % 256) :=
      mod_mul n _ _
    rw [hm, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]
    rw [Nat.mul_comm (n / 256 ^ k % 256) (256 ^ k)]
    omega

/-- Encoding and decoding big-endian bytes recovers the input modulo `256 ^ k`. -/
theorem ofBytesBE_toBytesBE (k n : Nat) : ofBytesBE (toBytesBE k n) = n % 256 ^ k := by
  simp [ofBytesBE, foldl_toBytesBE]

/-- A value fitting in `k` bytes round-trips through the big-endian codec. -/
theorem ofBytesBE_toBytesBE_of_lt {k n : Nat} (h : n < 256 ^ k) : ofBytesBE (toBytesBE k n) = n := by
  rw [ofBytesBE_toBytesBE, Nat.mod_eq_of_lt h]

/-- Encoding and decoding little-endian bytes recovers the input modulo `256 ^ k`. -/
theorem ofBytesLE_toBytesLE (k n : Nat) : ofBytesLE (toBytesLE k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [toBytesLE, ofBytesLE, Nat.mod_one]
  | succ k ih =>
    simp only [toBytesLE, ofBytesLE]
    rw [ih, Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide)), Nat.pow_succ,
      Nat.mul_comm (256 ^ k) 256, mod_mul n 256 (256 ^ k)]

/-- A value fitting in `k` bytes round-trips through the little-endian codec. -/
theorem ofBytesLE_toBytesLE_of_lt {k n : Nat} (h : n < 256 ^ k) : ofBytesLE (toBytesLE k n) = n := by
  rw [ofBytesLE_toBytesLE, Nat.mod_eq_of_lt h]

/-- Read exactly `k` big-endian bytes and return the value and the unread suffix, if present. -/
def readBytesBE (k : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  if k ≤ bs.length then some (ofBytesBE (bs.take k), bs.drop k) else none

/-- An exact-width read fails precisely when the input has fewer than `k` bytes. -/
theorem readBytesBE_eq_none_iff {k : Nat} {bs : List UInt8} :
    readBytesBE k bs = none ↔ bs.length < k := by
  by_cases h : k ≤ bs.length
  · rw [readBytesBE, ite_eq_left h]
    exact iff_of_false (Option.some_ne_none _) (Nat.not_lt_of_ge h)
  · rw [readBytesBE, ite_eq_right h]
    exact iff_of_true rfl (Nat.lt_of_not_ge h)

/-- Reading the first `xs.length` bytes of `xs ++ rest` leaves `rest` unread. -/
theorem readBytesBE_append (xs rest : List UInt8) :
    readBytesBE xs.length (xs ++ rest) = some (ofBytesBE xs, rest) := by
  have hlen : xs.length ≤ (xs ++ rest).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  rw [readBytesBE, ite_eq_left hlen, List.take_append_length, List.drop_left]

/-- Reading a big-endian encoding recovers its value modulo `256 ^ k` and the unread suffix. -/
theorem readBytesBE_toBytesBE_append (k n : Nat) (rest : List UInt8) :
    readBytesBE k (toBytesBE k n ++ rest) = some (n % 256 ^ k, rest) := by
  simpa only [length_toBytesBE, ofBytesBE_toBytesBE] using readBytesBE_append (toBytesBE k n) rest

/-- When the encoded value fits its width, reading recovers it exactly and leaves the suffix. -/
theorem readBytesBE_toBytesBE_append_of_lt {k n : Nat} (rest : List UInt8) (h : n < 256 ^ k) :
    readBytesBE k (toBytesBE k n ++ rest) = some (n, rest) := by
  rw [readBytesBE_toBytesBE_append, Nat.mod_eq_of_lt h]

/-- A fitting value can be read back starting at the byte offset after a prefix. -/
theorem readBytesBE_toBytesBE_at_offset {k n : Nat} (pre rest : List UInt8) (h : n < 256 ^ k) :
    (readBytesBE k ((pre ++ toBytesBE k n ++ rest).drop pre.length)).map Prod.fst = some n := by
  rw [List.append_assoc, List.drop_left, readBytesBE_toBytesBE_append_of_lt rest h]
  rfl

end Cslib
