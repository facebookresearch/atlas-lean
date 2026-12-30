/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs

/-!
# Unary code on positive integers

Bit lists are lists of booleans, with `true` for the bit `1` and `false` for the bit `0`. The
unary codeword of a positive integer `x` is `1^(x-1) 0`: `x - 1` ones followed by one terminating
zero. The single-codeword decoder reads ones up to the first zero: on a bit list `1^k 0 t` it
returns the integer `k + 1` together with the unread suffix `t`, and on a bit list with no zero
it returns `none`.

## Main definitions

* `Cslib.InformationRetrieval.unaryEncode`: the unary codeword `U(x)` of a positive integer.
* `Cslib.InformationRetrieval.unaryDecodeOne`: the single-codeword unary decoder.

## Main statements

* `Cslib.InformationRetrieval.unaryDecodeOne_replicate_append`: the decoder returns `k + 1` and
  the suffix `t` on `1^k 0 t`.
* `Cslib.InformationRetrieval.unaryDecodeOne_eq_none_iff`: the decoder returns `none` exactly on
  the bit lists with no zero.

## References

* [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression* (Section 2.2,
  p. 6, and Table 3, p. 7)][pibiri2020invertedv2]; the refereed version in ACM Computing Surveys
  53(6) (2021) (not read; unverified).
-/

public section

namespace Cslib.InformationRetrieval

/-- **Unary codeword.** For a positive integer `x`, the unary codeword `U(x) = 1^(x-1) 0`: the bit
list of `x - 1` ones (`true`) followed by a single terminating zero (`false`).

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression* (Section 2.2,
p. 6, and Table 3, p. 7)][pibiri2020invertedv2]. -/
def unaryEncode (x : ℕ+) : List Bool :=
  List.replicate ((x : ℕ) - 1) true ++ [false]

/-- **Single-codeword unary decoder.** On a bit list `s`, `unaryDecodeOne s` reads ones up to the
first zero. If `s = 1^k 0 t`, that is `k ≥ 0` ones, then a zero, then a suffix `t`, it returns
`some (k + 1, t)`; if `s` contains no zero, the empty list included, it returns `none`. These two
cases are `unaryDecodeOne_replicate_append` and `unaryDecodeOne_eq_none_iff`.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression* (Section 2.2,
p. 6)][pibiri2020invertedv2], which decodes by reading ones until a zero and adding one to their
number. The decoder's name and form, an `Option` result with `none` on bit lists that contain no
zero, are as on the ATLAS roadmap page *Unary code on positive integers*. -/
def unaryDecodeOne : List Bool → Option (ℕ+ × List Bool)
  | [] => none
  | false :: t => some (1, t)
  | true :: s => (unaryDecodeOne s).map fun p : ℕ+ × List Bool => ((p.1 : ℕ).succPNat, p.2)

/-- **Unfolding the unary codeword.** `U(x)` is the list of `x - 1` ones followed by one zero. -/
theorem unaryEncode_eq (x : ℕ+) : unaryEncode x = List.replicate ((x : ℕ) - 1) true ++ [false] := by
  simp only [unaryEncode]

/-- **Decoding a codeword followed by a suffix.** On `1^k 0 t`, the decoder returns the positive
integer `k + 1` and the suffix `t`.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression* (Section 2.2,
p. 6)][pibiri2020invertedv2], for the decoding procedure; this equation is derived here. -/
theorem unaryDecodeOne_replicate_append (k : ℕ) (t : List Bool) :
    unaryDecodeOne (List.replicate k true ++ false :: t) = some (k.succPNat, t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, unaryDecodeOne, ih]
    simp [Nat.succPNat_coe]

/-- **Bit lists the decoder rejects.** The decoder returns `none` exactly on the bit lists that
contain no zero.

Source: [G. E. Pibiri and R. Venturini, *Techniques for Inverted Index Compression* (Section 2.2,
p. 6)][pibiri2020invertedv2], for the decoding procedure; this equivalence is derived here. -/
theorem unaryDecodeOne_eq_none_iff (s : List Bool) : unaryDecodeOne s = none ↔ false ∉ s := by
  induction s with
  | nil => simp [unaryDecodeOne]
  | cons b s ih =>
    cases b with
    | false => simp [unaryDecodeOne]
    | true => simp [unaryDecodeOne, ih]

end Cslib.InformationRetrieval
