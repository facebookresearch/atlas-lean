/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.BitEncoding
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Basic
import MathlibExt.Data.Nat.BitEncodingLaws

/-!
# Minimal binary coding

For an alphabet of size `b`, `encode` uses either `k = Nat.log 2 b` bits or one more.
`Nat.log_eq_iff` characterizes `k` by the two consecutive powers of two. `Nat.toBitsBE`
and `Nat.ofBitsBE` give fixed-width big-endian bits and their value: by `Nat.ofBitsBE_cons`
the leading bit has weight two to the length of the remaining list. At width zero the
list is empty and its value is zero.
-/

@[expose] public section

namespace Cslib.InformationRetrieval.MinBinary

/-- Number of residues assigned a short codeword for an alphabet of positive size `b`. -/
def cutoff (b : ℕ+) : ℕ := 2 ^ (Nat.log 2 b.val + 1) - b.val

/-- **Minimal binary code.** For `k = ⌊log₂ b⌋` and `t = 2^(k+1) - b`, encode a residue
below `t` in `k` bits and any other residue plus `t` in `k+1` bits, most significant bit
first. A one-symbol alphabet uses the empty word.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*
(Article 125)][pibiri2021inverted] (not read; unverified).

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*
(arXiv:1908.10598v2, 3 August 2020, §2.2, p. 6)][pibiri2020invertedv2] (not read; unverified).

Source: [J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*
(§8, p. 21, and Table III, p. 21)][zobel2006inverted] (not read; unverified).

Source: Zobel and Moffat, author erratum for x = 2, b = 3,
<https://people.eng.unimelb.edu.au/ammoffat/abstracts/zm06compsurv.html> (not read; unverified). -/
def encode (b : ℕ+) (r : Fin b.val) : List Bool :=
  if r.val < cutoff b then Nat.toBitsBE (Nat.log 2 b.val) r.val
  else Nat.toBitsBE (Nat.log 2 b.val + 1) (r.val + cutoff b)

/-- Read `k = ⌊log₂ b⌋` bits of value `u`. Return `u` if it is below `cutoff b`; otherwise
read one more bit `a` and return `2u + a - cutoff b`. Success includes the unread suffix.
Return `none` if the prefix is incomplete or a required extra bit is missing.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression*
(arXiv:1908.10598v2, 3 August 2020, §2.4, p. 8)][pibiri2020invertedv2] (not read; unverified). -/
def decodeOne (b : ℕ+) (s : List Bool) : Option (ℕ × List Bool) :=
  let k := Nat.log 2 b.val
  let u := Nat.ofBitsBE (s.take k)
  if s.length < k then none
  else if u < cutoff b then some (u, s.drop k)
  else match s.drop k with
    | [] => none
    | a :: rest => some (2 * u + a.toNat - cutoff b, rest)

/-- At a power of two, the floor and ceiling widths agree, the cutoff is the alphabet size,
and all residues use the same fixed width. -/
theorem power_of_two (b : ℕ+) {m : ℕ} (h : b.val = 2 ^ m) :
    Nat.log 2 b.val = m ∧ Nat.clog 2 b.val = m ∧ cutoff b = b.val ∧
      ∀ r : Fin b.val, encode b r = Nat.toBitsBE m r.val := by
  have hk : Nat.log 2 b.val = m := by rw [h, Nat.log_pow (by decide : 1 < 2)]
  have ht : cutoff b = b.val := by rw [cutoff, hk, h, pow_succ]; omega
  refine ⟨hk, by rw [h, Nat.clog_pow 2 m (by decide)], ht, fun r => ?_⟩
  rw [encode, ht, ite_eq_left r.isLt, hk]

/-- Strictly between successive powers of two, the short width is the lower exponent,
one less than the ceiling logarithm, and the cutoff is the gap to the next power. -/
theorem between_powers (b : ℕ+) {m : ℕ} (lo : 2 ^ m < b.val) (hi : b.val < 2 ^ (m + 1)) :
    Nat.log 2 b.val = m ∧ Nat.clog 2 b.val = m + 1 ∧
      cutoff b = 2 ^ Nat.clog 2 b.val - b.val := by
  have hk := Nat.log_eq_of_pow_le_of_lt_pow lo.le hi
  have hc : Nat.clog 2 b.val = m + 1 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hi.le)
      ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr lo)
  exact ⟨hk, hc, by rw [cutoff, hk, hc]⟩

/-- For `b = 1` the sole residue needs no bits. -/
theorem encode_one (r : Fin 1) : encode 1 r = [] := by
  rw [(power_of_two 1 (m := 0) rfl).2.2.2 r]
  exact List.eq_nil_of_length_eq_zero (Nat.length_toBitsBE _ _)

private theorem decode_prefix (b : ℕ+) (p rest : List Bool) (hp : p.length = Nat.log 2 b.val) :
    decodeOne b (p ++ rest) =
      if Nat.ofBitsBE p < cutoff b then some (Nat.ofBitsBE p, rest)
      else match rest with
        | [] => none
        | a :: s => some (2 * Nat.ofBitsBE p + a.toNat - cutoff b, s) := by
  have hlen : ¬(p ++ rest).length < Nat.log 2 b.val := by simp [hp]
  simp only [decodeOne, hlen, ite_false, List.take_left' hp, List.drop_left' hp]

/-- Decoding an encoded residue consumes just its codeword, leaving any suffix intact,
including when the codeword has length zero. -/
theorem decodeOne_encode_append (b : ℕ+) (r : Fin b.val) (rest : List Bool) :
    decodeOne b (encode b r ++ rest) = some (r.val, rest) := by
  by_cases hs : r.val < cutoff b
  · have hfit : r.val < 2 ^ Nat.log 2 b.val := by
      have := Nat.pow_log_le_self 2 b.pos.ne'
      rw [cutoff, pow_succ] at hs
      omega
    rw [encode, ite_eq_left hs, decode_prefix _ _ _ (Nat.length_toBitsBE _ _),
      Nat.ofBitsBE_toBitsBE_of_lt hfit, ite_eq_left hs]
  · let k := Nat.log 2 b.val
    let word := Nat.toBitsBE (k + 1) (r.val + cutoff b)
    have hfit : r.val + cutoff b < 2 ^ (k + 1) := by
      have hb : b.val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      change r.val + (2 ^ (k + 1) - b.val) < _
      omega
    have hv : Nat.ofBitsBE word = r.val + cutoff b := Nat.ofBitsBE_toBitsBE_of_lt hfit
    let p := word.take k
    have hp : p.length = k := by simp [p, word]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show (word.drop k).length = 1 by simp [word])
    have he : word = p ++ [a] := by rw [← ha]; exact (List.take_append_drop _ _).symm
    rw [he, Nat.ofBitsBE_append, Nat.ofBitsBE_cons, show Nat.ofBitsBE [] = 0 from rfl] at hv
    simp only [List.length_singleton, pow_one, List.length_nil, pow_zero, mul_one, add_zero] at hv
    have ha₁ : a.toNat ≤ 1 := by cases a <;> decide
    have hlong : ¬Nat.ofBitsBE p < cutoff b := by omega
    rw [encode, ite_eq_right hs]
    change decodeOne b (word ++ rest) = _
    rw [he, List.append_assoc, decode_prefix _ _ _ hp, ite_eq_right hlong]
    change some (2 * Nat.ofBitsBE p + a.toNat - cutoff b, rest) = _
    rw [show 2 * Nat.ofBitsBE p + a.toNat - cutoff b = r.val by omega]

end Cslib.InformationRetrieval.MinBinary
