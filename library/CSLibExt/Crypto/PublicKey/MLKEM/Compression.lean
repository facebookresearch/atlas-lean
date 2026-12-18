/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Coefficient compression in ML-KEM

`coefficientCompression q d` gives the two scalar maps. For `n > 0`, the ring
`R_q = ℤ_q[X]/(X^n + 1)` is represented by `AdjoinRoot (X^n + 1)`.
`compressPolynomial` takes the coefficients of the canonical remainder modulo `X^n + 1` in
ascending degree order and compresses each one. `decompressPolynomial` decodes each entry of
the compressed vector and constructs the quotient class with those coefficients. Neither map
is defined as a ring homomorphism.

FIPS 203 fixes `q = 3329`, `n = 256` and uses `d < 12`. The roadmap uses odd `q` and `2^d < q`;
the scalar maps themselves are defined for every nonzero `q` and natural `d`, including `d = 0`.
`decompress_one_bit` gives the two decoded values at `d = 1`, including the upward tie at `q/2`
for odd `q`. Round-trip and error bounds are not part of this module.

## References

* National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation
  Mechanism Standard*, FIPS 203 (2024), [doi:10.6028/NIST.FIPS.203](https://doi.org/10.6028/NIST.FIPS.203),
  §2.3 (ties), §2.4.4, Eqs. (2.4)–(2.5) (polynomial representatives), §2.4.8, Eq. (2.15)
  (entrywise lifting), and §4.2.1, Eqs. (4.7)–(4.8).
* Roberto Avanzi, Joppe Bos, Léo Ducas, Eike Kiltz, Tancrède Lepoint, Vadim Lyubashevsky,
  John M. Schanck, Peter Schwabe, Gregor Seiler, and Damien Stehlé, *CRYSTALS-Kyber:
  Algorithm Specifications And Supporting Documentation* (version 3.02, August 4, 2021),
  §1.1, pp. 4–5 (rounding, compression, and the one-bit case).
-/

public section

namespace Cslib.Crypto.PublicKey.MLKEM

/-- **ML-KEM coefficient compression and decompression.** For nonzero `q` and natural width `d`,
return the two scalar functions with respective domains `ZMod q` and `ZMod (2^d)`. On the least
nonnegative representatives `x` and `y`, they round `2^d * x / q` and `q * y / 2^d` in `ℚ` to
nearest integers with ties toward positive infinity, then take the residues modulo `2^d` and `q`,
respectively. Both denominators are positive; this also defines the maps at width zero. These are
FIPS 203, §4.2.1, Eqs. (4.7)–(4.8), at `q = 3329` and `d < 12`. -/
def coefficientCompression (q d : ℕ) [NeZero q] :
    (ZMod q → ZMod (2 ^ d)) × (ZMod (2 ^ d) → ZMod q) :=
  (fun x ↦ (round ((2 : ℚ) ^ d * x.val / q) : ZMod (2 ^ d)),
   fun y ↦ (round ((q : ℚ) * y.val / (2 : ℚ) ^ d) : ZMod q))

/-- **Compression from a rounding interval.** For nonzero `q`, natural width `d` and an integer
`k`, if the scaled canonical representative of `x : ZMod q` is in `[k - 1/2, k + 1/2)`, then
compression gives the residue of `k` modulo `2^d`. The left endpoint is included. -/
lemma compress_eq_of_mem_Ico {q d : ℕ} [NeZero q] {x : ZMod q} {k : ℤ}
    (h : (2 : ℚ) ^ d * x.val / q ∈ Set.Ico ((k : ℚ) - 1 / 2) (k + 1 / 2)) :
    (coefficientCompression q d).1 x = (k : ZMod (2 ^ d)) := by
  simp only [coefficientCompression, round_eq_iff.mpr h]

/-- **Decompression from a rounding interval.** For nonzero `q`, natural width `d` and an integer
`k`, if the scaled canonical representative of `y : ZMod (2^d)` is in `[k - 1/2, k + 1/2)`, then
decompression gives the residue of `k` modulo `q`. The left endpoint is included. -/
lemma decompress_eq_of_mem_Ico {q d : ℕ} [NeZero q] {y : ZMod (2 ^ d)} {k : ℤ}
    (h : (q : ℚ) * y.val / (2 : ℚ) ^ d ∈ Set.Ico ((k : ℚ) - 1 / 2) (k + 1 / 2)) :
    (coefficientCompression q d).2 y = (k : ZMod q) := by
  simp only [coefficientCompression, round_eq_iff.mpr h]

/-- **One-bit decompression.** For nonzero `q` at width one, decompression of `0` gives `0` and
of `1` gives the residue of `(q + 1) / 2` (natural division) modulo `q`. In particular, for odd
`q`, the second value rounds the half-integer `q/2` up, as in the CRYSTALS-Kyber 3.02
specification, §1.1, p. 5. -/
lemma decompress_one_bit (q : ℕ) [NeZero q] :
    (coefficientCompression q 1).2 0 = 0 ∧
    (coefficientCompression q 1).2 1 = ((q + 1) / 2 : ℕ) := by
  constructor
  · simp [coefficientCompression]
  · simp only [coefficientCompression, pow_one, show (1 : ZMod 2).val = 1 by decide,
      Nat.cast_one, mul_one]
    rw [round_eq_div, mul_comm (2 : ℚ), div_mul_cancel₀ _ (by decide), Int.floor_natCast]
    have h : ((q : ℤ) + 1) / 2 = (((q + 1) / 2 : ℕ) : ℤ) := by omega
    rw [h, Int.cast_natCast]

open Polynomial
open scoped BigOperators

private theorem negacyclic_monic {q n : ℕ} (hn : 0 < n) :
    (X ^ n + 1 : (ZMod q)[X]).Monic := by
  simpa only [C_1] using monic_X_pow_add_C (1 : ZMod q) hn.ne'

/-- **ML-KEM compression of a polynomial class.** For nonzero `q`, `n > 0` and natural width
`d`, take the canonical remainder of the input class modulo `X^n + 1` and compress its
coefficients at indices `0, …, n - 1`. The output is a length-`n` vector of residues modulo
`2^d`. See FIPS 203, §2.4.4, Eqs. (2.4)–(2.5), and §2.4.8, Eq. (2.15), at `n = 256`. -/
noncomputable def compressPolynomial {q n : ℕ} [NeZero q] (d : ℕ) (hn : 0 < n)
    (f : AdjoinRoot (X ^ n + 1 : (ZMod q)[X])) : Fin n → ZMod (2 ^ d) :=
  fun i ↦ (coefficientCompression q d).1
    ((AdjoinRoot.modByMonicHom (negacyclic_monic hn) f).coeff i)

/-- **ML-KEM decompression of a coefficient vector.** For nonzero `q` and natural width `d`,
decode each entry of the length-`n` vector of residues modulo `2^d`. Return the class modulo
`X^n + 1` of the polynomial with these coefficients in ascending degree order. At `n = 0` this
uses the empty sum. See FIPS 203, §2.4.4 and §4.2.1, Eq. (4.8). -/
noncomputable def decompressPolynomial {q n : ℕ} [NeZero q] (d : ℕ) (a : Fin n → ZMod (2 ^ d)) :
    AdjoinRoot (X ^ n + 1 : (ZMod q)[X]) :=
  AdjoinRoot.mk _ (∑ i : Fin n, monomial i ((coefficientCompression q d).2 (a i)))

/-- **Decompression of an empty coefficient vector.** For any nonzero modulus `q` and natural
width `d`, decompressing a length-zero vector gives the zero class modulo `X^0 + 1`. -/
lemma decompressPolynomial_empty {q : ℕ} [NeZero q] (d : ℕ) (a : Fin 0 → ZMod (2 ^ d)) :
    decompressPolynomial (q := q) d a = 0 := by
  simp [decompressPolynomial]

/-- **Compression from a polynomial representative.** For nonzero `q`, `n > 0`, and natural
width `d`, compressing the class of any representative `f` at index `i : Fin n` compresses
the `i`-th coefficient of `f %ₘ (X^n + 1)`, even when `f` has degree at least `n`. -/
lemma compressPolynomial_mk_apply {q n : ℕ} [NeZero q] (d : ℕ) (hn : 0 < n)
    (f : (ZMod q)[X]) (i : Fin n) :
    compressPolynomial d hn (AdjoinRoot.mk _ f) i =
      (coefficientCompression q d).1 ((f %ₘ (X ^ n + 1)).coeff i) := by
  simp only [compressPolynomial, AdjoinRoot.modByMonicHom_mk]

/-- **Canonical polynomial after decompression.** For nonzero `q`, `n > 0`, and natural width
`d`, the canonical remainder of the decompressed class is the polynomial whose coefficient at
`i : Fin n` is the scalar decompression of `a i`, and whose higher coefficients vanish. -/
lemma modByMonicHom_decompressPolynomial {q n : ℕ} [NeZero q] (d : ℕ) (hn : 0 < n)
    (hg : (X ^ n + 1 : (ZMod q)[X]).Monic) (a : Fin n → ZMod (2 ^ d)) :
    AdjoinRoot.modByMonicHom hg (decompressPolynomial d a) =
      ∑ i : Fin n, monomial i ((coefficientCompression q d).2 (a i)) := by
  nontriviality ZMod q
  rw [decompressPolynomial, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hg).mpr]
  have hdeg : (X ^ n + 1 : (ZMod q)[X]).degree = n := by
    simpa only [C_1] using degree_X_pow_add_C hn (1 : ZMod q)
  rw [hdeg]
  simpa only [C_mul_X_pow_eq_monomial] using
    degree_sum_fin_lt (fun i : Fin n ↦ (coefficientCompression q d).2 (a i))

end Cslib.Crypto.PublicKey.MLKEM
