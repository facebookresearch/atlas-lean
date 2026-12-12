/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicPrimeSumsSumSquarefreeKPrimePowMulAlternatingHyperharmonicTypeIIsEquivalent
import Mathlib.Tactic.NormNum

/-!
# Tests for Type I alternating hyperharmonic weighted sums

All fourteen conclusions are specialized to `α = 2`, `m = 3`, `k = 3`, `q = 3`, `y = 2`.
An additional filtered-sum test uses `y = 1` and the negative logarithmic exponent `-2`.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Theorem 12 (`jis-2024-24.4.1-thm-12`).
-/

namespace MathlibExtTest.NumberTheory
namespace HyperharmonicPrimeSumsSumSquarefreeKPrimePowMulAlternatingHyperharmonicTypeIIsEquivalent
open MetaMathlibExt Asymptotics Filter Finset

private noncomputable def pk (l : ℕ) : ℕ :=
  Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 3) (l - 1)

private noncomputable def HI (s : ℝ) (r n : ℕ) : ℝ :=
  signedIteratedPartialSum true (generalizedHarmonic s) r n

private noncomputable def Z : ℝ := ∑' i : ℕ, 1 / (i : ℝ) ^ 3

private theorem odd_harmonic_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * (HI 1 5 l) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 9 * Real.log x ^ 5 / (1152 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem odd_harmonic_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * (HI 1 5 l) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 9 * Real.log (Real.log x) ^ 14 / (589824 * Real.log x ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

private theorem odd_zeta_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * (HI 3 5 l) ^ 3) ~[atTop]
      fun x : ℕ => Z ^ 3 * (x : ℝ) ^ 9 * Real.log x ^ 2 / (1152 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem odd_zeta_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * (HI 3 5 l) ^ 3) ~[atTop]
      fun x : ℕ => Z ^ 3 * (x : ℝ) ^ 9 * Real.log (Real.log x) ^ 14 /
        (589824 * Real.log x ^ 7) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

private theorem signed_even_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * ((-1 : ℝ) ^ (l - 1) * HI 1 4 l) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 6 * Real.log x ^ 5 / (96 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem signed_even_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * ((-1 : ℝ) ^ (l - 1) * HI 1 4 l) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 6 * Real.log (Real.log x) ^ 8 / (6144 * Real.log x) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

private theorem odd_subsequence_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * (HI 1 4 (2 * l - 1)) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 6 * Real.log x ^ 5 / (12 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem negative_even_subsequence_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * (-HI 1 4 (2 * l)) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 6 * Real.log x ^ 5 / (12 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem odd_subsequence_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * (HI 1 4 (2 * l - 1)) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 6 * Real.log (Real.log x) ^ 8 / (768 * Real.log x) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

private theorem negative_even_subsequence_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * (-HI 1 4 (2 * l)) ^ 3) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 6 * Real.log (Real.log x) ^ 8 / (768 * Real.log x) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

private theorem odd_zeta_subsequence_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * (HI 3 4 (2 * l - 1)) ^ 3) ~[atTop]
      fun x : ℕ => (Z + alternatingZeta 3) ^ 3 * (x : ℝ) ^ 6 * Real.log x ^ 2 /
        (12 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem odd_zeta_subsequence_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * (HI 3 4 (2 * l - 1)) ^ 3) ~[atTop]
      fun x : ℕ => (Z + alternatingZeta 3) ^ 3 * (x : ℝ) ^ 6 * Real.log (Real.log x) ^ 8 /
        (768 * Real.log x ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

private theorem negative_even_zeta_subsequence_sum :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, (pk l : ℝ) ^ 2 * (-HI 3 4 (2 * l)) ^ 3) ~[atTop]
      fun x : ℕ => (Z - alternatingZeta 3) ^ 3 * (x : ℝ) ^ 6 * Real.log x ^ 2 /
        (12 * Real.log (Real.log x) ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Z, Nat.factorial]
    ring

private theorem negative_even_zeta_subsequence_filtered :
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * (-HI 3 4 (2 * l)) ^ 3) ~[atTop]
      fun x : ℕ => (Z - alternatingZeta 3) ^ 3 * (x : ℝ) ^ 6 * Real.log (Real.log x) ^ 8 /
        (768 * Real.log x ^ 4) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.2
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
    congr 1
  · norm_num [Z, Nat.factorial]

public theorem negative_logarithmic_exponent :
    let pk : ℕ → ℕ := fun l =>
      Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 3) (l - 1)
    (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => pk l ≤ x),
      (pk l : ℝ) ^ 2 * ((-1 : ℝ) ^ (l - 1) *
        signedIteratedPartialSum true (generalizedHarmonic 1) 2 l) ^ 3)
      ~[atTop]
      fun x : ℕ => (x : ℝ) ^ 3 * Real.log (Real.log x) ^ 2 /
        (48 * Real.log x ^ (-2 : ℤ)) := by
  intro pk
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeI_isEquivalent
    (α := 2) (m := 3) (k := 3) (q := 3) (y := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · norm_num [pk, HI]
  · norm_num [Nat.factorial]

end HyperharmonicPrimeSumsSumSquarefreeKPrimePowMulAlternatingHyperharmonicTypeIIsEquivalent
end MathlibExtTest.NumberTheory
