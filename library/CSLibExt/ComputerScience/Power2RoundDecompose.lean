/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.MLDSA.Decompositions

/-!
# Joint rounding with an admissible Decompose radix

For an odd prime modulus `q` and an admissible Decompose radix `α = 2 * γ₂` dividing `q - 1`
with `2 * α < q`, this module proves `power2Round_decompose_spec`: the exact Power2Round
equation with its centered low-part bound, the preliminary Decompose parts with the
wraparound correction, the quotient bound `2 ≤ (q - 1) / α`, the corrected output bounds with
modular reconstruction, and the coefficientwise polynomial and vector lifts. The proof
instantiates the scalar and lifted lemmas of `Decompositions`, rescales the doubled bounds by
`α = 2 * γ₂`, and a private helper `exists_centered_parts` obtains the preliminary parts
from Mathlib's `ZMod.valMinAbs` API.

Sources: Léo Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*,
IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), §2.4,
https://doi.org/10.13154/tches.v2018.i1.238-268; National Institute of Standards and Technology,
*Module-Lattice-Based Digital Signature Standard*, FIPS 204 (2024), §7.4, Algorithms 35–38,
https://doi.org/10.6028/NIST.FIPS.204.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.MLDSA

open Polynomial

/-- Centered division parts exist for every residue: for nonzero `α` and `r : ZMod q`, there are
integers `hi` and `lo` with `r.val = hi * α + lo` and `-α < 2 * lo ≤ α`, from Mathlib's
`ZMod.valMinAbs` API. -/
private lemma exists_centered_parts {q α : ℕ} [NeZero α] (r : ZMod q) :
    ∃ hi lo : ℤ, (r.val : ℤ) = hi * α + lo ∧ lo * 2 ∈ Set.Ioc (-(α : ℤ)) α := by
  refine ⟨(((r.val : ℤ) - (r.val : ZMod α).valMinAbs) / α),
    (r.val : ZMod α).valMinAbs, ?_, ZMod.valMinAbs_mem_Ioc _⟩
  have hdvd : (α : ℤ) ∣ (r.val : ℤ) - (r.val : ZMod α).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.coe_valMinAbs, sub_self]
  rw [Int.ediv_mul_cancel_of_dvd hdvd, sub_add_cancel]

/-- **Joint rounding with an admissible Decompose radix.** Fix a positive integer `q` and a
positive even `α = 2 * γ₂` dividing `q - 1` with `2 * α < q` throughout. Use the
canonical representative `r.val` in `[0, q)`. Power2Round reconstructs it with radix `2 ^ d`
and a low part in `(-2 ^ d / 2, 2 ^ d / 2]`, choosing the positive endpoint on a tie.
The doubled bound below is the interval `(-2 ^ (d - 1), 2 ^ (d - 1)]` for positive `d`
and also describes the existing width-zero operation.

For a positive even divisor `α = 2 * γ₂` of `q - 1` with `2 * α < q`, preliminary
Decompose parts reconstruct `r.val` with low part in `(-γ₂, γ₂]`. If their multiple is
`q - 1`, the output is `(0, lo - 1)`; otherwise it is `(hi, lo)`. HighBits and LowBits
are the output's first and second projections. HighBits lies in `[0, (q - 1) / α)`;
after correction LowBits lies in `[-γ₂, γ₂]`, and reconstruction holds modulo `q`.

Both operations act coefficientwise on polynomials and vectors. Here `R_q` is the
standardized ring `ZMod q[X] / (X ^ 256 + 1)`, represented by `AdjoinRoot`; coefficients
are read from canonical remainders, and vectors have arbitrary natural length `k`.
Projecting each output pair gives coefficientwise HighBits and LowBits.

Sources: Léo Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*,
IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), §2.4,
https://doi.org/10.13154/tches.v2018.i1.238-268; National Institute of Standards and Technology,
*Module-Lattice-Based Digital Signature Standard*, FIPS 204 (2024), §7.4, Algorithms 35–38,
https://doi.org/10.6028/NIST.FIPS.204.
The sources take `q` to be an odd prime (`Odd q` already follows from `2 ∣ α ∣ q - 1` and
`2 * α < q`); the version without primality of `q` is derived here. -/
public theorem power2Round_decompose_spec {q α : ℕ} [NeZero q] [NeZero α]
    (γ₂ : ℕ) (hα : α = 2 * γ₂)
    (hdvd : α ∣ q - 1) (hsize : 2 * α < q) :
    (∀ (d : ℕ) (r : ZMod q) (hi lo : ℤ),
      power2Round d r = (hi, lo) ↔
        (r.val : ℤ) = hi * (2 ^ d : ℤ) + lo ∧
          lo * 2 ∈ Set.Ioc (-(2 ^ d : ℤ)) (2 ^ d)) ∧
    (∀ r : ZMod q, ∃ hi lo : ℤ,
      (r.val : ℤ) = hi * α + lo ∧ lo ∈ Set.Ioc (-(γ₂ : ℤ)) γ₂ ∧
        decompose α r =
          if (r.val : ℤ) - lo = (q : ℤ) - 1 then (0, lo - 1) else (hi, lo)) ∧
    (2 ≤ (q - 1) / α) ∧
    (∀ r : ZMod q,
      (0 ≤ (decompose α r).1 ∧ (decompose α r).1 < ((q : ℤ) - 1) / α) ∧
        (decompose α r).2 ∈ Set.Icc (-(γ₂ : ℤ)) γ₂ ∧
        (((decompose α r).1 * α + (decompose α r).2 : ℤ) : ZMod q) = r) ∧
    (∀ (d : ℕ) (p : (ZMod q)[X]) (j : Fin 256),
      power2RoundCoeffs d (AdjoinRoot.mk _ p) j =
        power2Round d ((p %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (p : (ZMod q)[X]) (j : Fin 256),
      decomposeCoeffs α (AdjoinRoot.mk _ p) j =
        decompose α ((p %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (k d : ℕ) (v : Fin k → (ZMod q)[X]) (i : Fin k) (j : Fin 256),
      power2RoundVector d (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
        power2Round d (((v i) %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (k : ℕ) (v : Fin k → (ZMod q)[X]) (i : Fin k) (j : Fin 256),
      decomposeVector α (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
        decompose α (((v i) %ₘ (X ^ 256 + 1)).coeff j)) := by
  have hα' : (α : ℤ) = 2 * (γ₂ : ℤ) := by exact_mod_cast hα
  have heven : Even α := ⟨γ₂, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun d r hi lo => power2Round_eq_iff
  · intro r
    obtain ⟨hi, lo, hx, hlo⟩ := exists_centered_parts (α := α) r
    refine ⟨hi, lo, hx, ?_, ?_⟩
    · obtain ⟨hl, hu⟩ := hlo
      exact ⟨by omega, by omega⟩
    · have hcond : hi * (α : ℤ) = (r.val : ℤ) - lo := by omega
      rw [decompose_eq_of_parts hx hlo, hcond]
  · rw [Nat.le_div_iff_mul_le (NeZero.pos α)]
    omega
  · intro r
    have h := decompose_spec heven hdvd hsize r
    refine ⟨⟨h.1.1, h.1.2⟩, ?_, h.2.2⟩
    · obtain ⟨hl, hu⟩ := h.2.1
      exact ⟨by omega, by omega⟩
  · exact fun d p j => power2RoundCoeffs_mk_apply d p j
  · exact fun p j => decomposeCoeffs_mk_apply α p j
  · exact fun k d v i j => power2RoundVector_mk_apply (k := k) d v i j
  · exact fun k v i j => decomposeVector_mk_apply (k := k) α v i j

end Cslib.Crypto.Signatures.MLDSA
