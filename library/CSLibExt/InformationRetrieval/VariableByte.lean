/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Variable-byte code for positive gaps

The most significant base-128 digit comes first. A set high bit ends a codeword.
`decodeOne` and `decodeList` read naturals without checking for shortest representations.
`decodePosList` rejects a decoded zero but does not impose a canonicality check.
-/

@[expose] public section

namespace Cslib.InformationRetrieval.VB

/-- A byte has values from 0 through 255. The low seven bits carry a digit, and the
high bit distinguishes a final byte from a continuing one. -/
abbrev Byte := Fin 256

/-- Scan a single codeword with initial accumulator `a`. An unmarked byte `c` updates the
accumulator to `128 * a + c`. A marked byte supplies the last digit `c - 128` and leaves
the remaining bytes untouched. Reaching the end without a marked byte is an error. -/
def decodeAux : ℕ → List Byte → Option (ℕ × List Byte)
  | _, [] => none
  | a, c :: cs =>
    if c.val < 128 then decodeAux (128 * a + c.val) cs
    else some (128 * a + (c.val - 128), cs)

/-- Decode one natural number from the front of a byte list, returning the unread suffix.
Zero and leading zeros are allowed. An empty or unterminated input returns `none`. -/
def decodeOne : List Byte → Option (ℕ × List Byte) := decodeAux 0

-- Reading k bytes multiplies the bound on the accumulator by 128^k.
private theorem consumed {a x : ℕ} {s t : List Byte} (h : decodeAux a s = some (x, t)) :
    t.length < s.length ∧ x < (a + 1) * 128 ^ (s.length - t.length) := by
  induction s generalizing a with
  | nil => simp [decodeAux] at h
  | cons c cs ih =>
    rw [decodeAux] at h
    split at h
    · obtain ⟨short, bound⟩ := ih h
      rw [List.length_cons, Nat.succ_sub short.le, Nat.pow_succ]
      refine ⟨short.trans (Nat.lt_succ_self _), bound.trans_le ?_⟩
      rw [Nat.mul_comm (128 ^ _), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [List.length_cons, Nat.add_sub_cancel_left, pow_one]
      omega

/-- The low seven bits of `n` as a byte with its high bit clear. -/
def payload (n : ℕ) : Byte := ⟨n % 128, by omega⟩

/-- The low seven bits of `n` with the termination bit set. -/
def stopByte (n : ℕ) : Byte := ⟨n % 128 + 128, by omega⟩

/-- Base-128 digits, most significant first, with `[0]` for zero. The final digit is
explicit because `Nat.digits` gives zero the empty expansion. -/
def digits (n : ℕ) : List Byte :=
  ((Nat.digits 128 (n / 128)).reverse.map payload) ++ [payload n]

/-- A single digit suffices below 128. Otherwise the last digit follows the expansion of
the quotient by 128. In particular the digit list of zero is `[0]`. -/
theorem digits_eq (n : ℕ) : digits n =
    if n < 128 then [payload n] else digits (n / 128) ++ [payload n] := by
  split
  · rename_i h
    simp [digits, Nat.div_eq_of_lt h]
  · have hn : n / 128 ≠ 0 := by omega
    unfold digits
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 128) hn]
    simp [payload]

/-- Encode a positive integer by setting the high bit of its last digit only. -/
def encode (x : ℕ+) : List Byte := (digits x.val).dropLast ++ [stopByte x.val]

/-- The number of bytes in the encoding is the number of base-128 digits of `x`. -/
theorem length_encode (x : ℕ+) : (encode x).length = (Nat.digits 128 x.val).length := by
  rw [Nat.digits_eq_cons_digits_div (n := x.val) (by decide : 1 < 128) x.property.ne']
  simp [encode, digits]

/-- The encoder uses no more bytes than any prefix the raw decoder reads as `x`.
This includes prefixes with leading zeros and allows any unread suffix. -/
theorem encode_minimal (x : ℕ+) {s t : List Byte} (h : decodeOne s = some (x.val, t)) :
    (encode x).length ≤ s.length - t.length := by
  rw [length_encode, Nat.digits_length_le_iff (by decide : 1 < 128)]
  simpa using (consumed (a := 0) h).2

-- The unmarked digits of n take the accumulator from zero to n without stopping.
private lemma read_digits (n : ℕ) (s : List Byte) :
    decodeAux 0 ((Nat.digits 128 n).reverse.map payload ++ s) = decodeAux n s := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 128) hn, List.reverse_cons,
      List.map_append, List.append_assoc, ih _ (Nat.div_lt_self (by omega) (by decide))]
    simp [decodeAux, payload, Nat.mod_lt _ (by decide : 0 < 128), Nat.div_add_mod]

/-- Reading the encoder's output gives back its positive input with no bytes left. -/
theorem decodeOne_encode (x : ℕ+) : decodeOne (encode x) = some (x.val, []) := by
  rw [decodeOne, encode, digits, List.dropLast_concat, read_digits]
  simp [decodeAux, stopByte, Nat.div_add_mod]

/-- The encoding has a final marked byte with the correct payload. Every earlier byte is
unmarked, and the first of those bytes, if present, is nonzero. -/
theorem encode_shape (x : ℕ+) :
    ∃ p : List Byte, encode x = p ++ [stopByte x.val] ∧
      128 ≤ (stopByte x.val).val ∧ (stopByte x.val).val % 128 = x.val % 128 ∧
      (∀ c ∈ p, c.val < 128) ∧ (p ≠ [] → 0 < (p.headD 0).val) := by
  rw [encode, digits, List.dropLast_concat]
  refine ⟨_, rfl, by simp [stopByte], by simp [stopByte], ?_, ?_⟩
  · intro c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    exact Nat.mod_lt _ (by decide)
  · intro hp
    have ne : x.val / 128 ≠ 0 := by
      intro h
      simp [h] at hp
    have hd := Nat.digits_ne_nil_iff_ne_zero (b := 128) |>.mpr ne
    rw [List.headD_eq_head?, List.head?_map, List.head?_reverse,
      List.getLast?_eq_some_getLast hd]
    change 0 < ((Nat.digits 128 (x.val / 128)).getLast hd) % 128
    rw [Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide : 1 < 128) (List.getLast_mem hd))]
    exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero _ ne)

/-- Concatenate the codewords of the gaps in order, with no bytes for the empty list. -/
def encodeList (xs : List ℕ+) : List Byte := xs.flatMap encode

/-- Decode consecutive natural numbers, retaining zero entries. The empty stream gives
`some []`. Failure to find a terminator for any word makes the entire decoding fail. -/
def decodeList (s : List Byte) : Option (List ℕ) :=
  if s.isEmpty then some [] else
    match _h : decodeOne s with
    | none => none
    | some (x, t) => (decodeList t).map (x :: ·)
termination_by s.length
decreasing_by exact (consumed (a := 0) _h).1

/-- **Variable-byte code.** Decode a byte stream into positive gaps. `decodeList` reads
base-128 digits in big-endian order, ending each word at the first byte with high bit one.
An unterminated word or any zero entry causes failure. Leading zeros in a word denoting a
positive integer are allowed. The empty stream gives `some []`. The corresponding `encodeList`
concatenates the shortest encodings of the positive integers, with no separators.

Source: [C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*
(online edition of 1 April 2009, §5.3.1, Figure 5.8 and Table 5.4, pp. 96–98)][manning2008iir]
(not read; unverified).

Source: [J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*
(§8, p. 20)][zobel2006inverted] (not read; unverified).

Source: [D. Lemire and L. Boytsov, *Decoding billions of integers per second through
vectorization*][lemire2015decoding] (not read; unverified). The worked example uses
little-endian order [in arXiv:1209.2137v7 (§2.4, p. 4)][lemire2021decodingv7]
(not read; unverified).

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index
Compression*][pibiri2021inverted] (not read; unverified). The continuation bit has the
opposite polarity [in arXiv:1908.10598v2 (§2.9, p. 10)][pibiri2020invertedv2]
(not read; unverified). -/
def decodePosList (s : List Byte) : Option (List ℕ+) :=
  (decodeList s).bind fun ns ↦
    if h : ∀ n ∈ ns, 0 < n then some (ns.pmap (fun n hn ↦ n.toPNat hn) h) else none

/-- Positive decoding succeeds with a given list exactly when raw decoding returns the
same entries as naturals. This characterization is derived here. -/
theorem decodePosList_eq_some_iff (s : List Byte) (xs : List ℕ+) :
    decodePosList s = some xs ↔ decodeList s = some (xs.map PNat.val) := by
  rw [decodePosList, Option.bind_eq_some_iff]
  have erase (ns : List ℕ) (h : ∀ n ∈ ns, 0 < n) :
      (ns.pmap (fun n hn ↦ n.toPNat hn) h).map PNat.val = ns := by
    rw [List.map_pmap]
    exact (List.pmap_eq_map (f := id) h).trans (List.map_id _)
  constructor
  · rintro ⟨ns, raw, eq⟩
    split at eq
    · rename_i h
      rw [← Option.some.inj eq, erase ns h, raw]
    · contradiction
  · intro raw
    refine ⟨_, raw, ?_⟩
    have h : ∀ n ∈ xs.map PNat.val, 0 < n := by
      intro n hn
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
      exact x.property
    rw [dite_eq_left h]
    exact congrArg some ((List.map_injective_iff.mpr PNat.coe_injective) (erase _ h))

/-- Leading zero bytes do not change the first decoded value or its suffix. -/
theorem decodeOne_leading_zeros (k : ℕ) (s : List Byte) :
    decodeOne (List.replicate k 0 ++ s) = decodeOne s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

/-- Padding the first word of a nonempty stream with zero bytes does not change the
positive decoder's result. -/
theorem decodePosList_leading_zeros (k : ℕ) {s : List Byte} (hs : s ≠ []) :
    decodePosList (List.replicate k 0 ++ s) = decodePosList s := by
  have raw : decodeList (List.replicate k 0 ++ s) = decodeList s := by
    rw [decodeList, decodeList.eq_def s, List.isEmpty_append, List.isEmpty_eq_false_iff.mpr hs,
      Bool.and_false, decodeOne_leading_zeros]
  rw [decodePosList, decodePosList, raw]

end Cslib.InformationRetrieval.VB
