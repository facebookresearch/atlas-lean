/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLK
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# Generating function of `(4, 9)`-regular partitions at odd arguments

The theorem gives the odd generating function. The proof combines the three-dissections of
Ramanujan's psi function and an Euler quotient, transfers the resulting polynomial identity
to integer power series, and extracts odd coefficients from the restricted-partition product.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of
Kathiravan, Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of
Integer Sequences 28 (2025), Article 25.6.1.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

open QPochhammer one_div_f1_pow_four_eight_twelve_two_dissection

private lemma analytic_polynomial (q : ℂ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    let E := fun k : ℕ => eulerFunction (q ^ k)
    E 9 ^ 2 * E 2 ^ 3 * E 12 * E 36 = E 1 ^ 2 * E 4 * E 12 * E 18 ^ 3 +
      2 * q * E 1 * E 9 * E 4 ^ 2 * E 6 * E 36 ^ 2 := by
  intro E
  have small (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h hk
  have ne (k : ℕ) (hk : k ≠ 0) : E k ≠ 0 := euler_ne (small k hk)
  have hE (k : ℕ) (hk : k ≠ 0) : qPochhammerInfRaw (q ^ k) (q ^ k) = E k :=
    qPochhammerInfRaw_eq_eulerFunction (small k hk)
  have hE1 : qPochhammerInfRaw q q = E 1 := by simpa only [pow_one] using hE 1 one_ne_zero
  have hp := ramanujanPsi_three_dissection q h
  have hn := ramanujanPsi_neg_dissection q h
  have hu := ramanujanPsi_three_dissection (q ^ 2) (small 2 two_ne_zero)
  have ht := eulerFunction_sq_mul_three_dissection (pow_ne_zero 2 hq) (small 2 two_ne_zero)
  simp only [← pow_mul] at hu ht
  simp (disch := decide) only [hE, hE1] at hp hn hu
  change E 4 ^ 2 / E 2 = E 12 * E 18 ^ 2 / (E 6 * E 36) + q ^ 2 * E 36 ^ 2 / E 18 at hu
  change E 2 ^ 2 * E 12 * E 18 * E 36 =
    E 4 * E 12 * E 18 ^ 3 - 2 * q ^ 2 * E 4 * E 6 * E 36 ^ 3 at ht
  have P : E 2 ^ 2 * E 3 * E 18 * E 9 - E 1 * E 6 * E 9 ^ 3 -
      q * E 1 * E 3 * E 18 ^ 3 = 0 := by
    field_simp [ne 1 one_ne_zero, ne 3 (by decide), ne 9 (by decide), ne 18 (by decide)] at hp
    linear_combination hp
  have N : E 1 * E 4 * E 6 ^ 2 * E 9 ^ 2 * E 36 ^ 2 * E 18 -
      E 2 * E 3 * E 12 * E 18 ^ 6 + q * E 2 * E 6 ^ 2 * E 9 ^ 3 * E 36 ^ 3 = 0 := by
    field_simp [ne 2 two_ne_zero, ne 6 (by decide), ne 9 (by decide), ne 18 (by decide),
      ne 36 (by decide)] at hn
    linear_combination hn
  have U : E 4 ^ 2 * E 6 * E 18 * E 36 - E 2 * E 12 * E 18 ^ 3 -
      q ^ 2 * E 2 * E 6 * E 36 ^ 3 = 0 := by
    field_simp [ne 2 two_ne_zero, ne 6 (by decide), ne 18 (by decide), ne 36 (by decide)] at hu
    linear_combination hu
  have T : E 2 ^ 2 * E 12 * E 18 * E 36 - E 4 * E 12 * E 18 ^ 3 +
      2 * q ^ 2 * E 4 * E 6 * E 36 ^ 3 = 0 := by
    linear_combination ht
  have hnonzero : q * E 6 ^ 2 * E 9 ^ 2 * E 18 * E 36 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq
      (pow_ne_zero 2 (ne 6 (by decide)))) (pow_ne_zero 2 (ne 9 (by decide))))
      (ne 18 (by decide))) (pow_ne_zero 2 (ne 36 (by decide)))
  apply mul_left_cancel₀ hnonzero
  linear_combination
    (E 2 * E 12 ^ 2 * E 18 ^ 6) * P +
    (E 12 * (E 2 ^ 2 * E 18 * E 9 - q * E 1 * E 18 ^ 3)) * N -
    (E 6 * E 9 ^ 3 * E 18 * E 1 * E 12 * E 18 ^ 2) * U -
    (E 6 ^ 2 * E 9 ^ 3 * E 18 * E 1 * E 4 * E 36) * T

private lemma formal_polynomial :
    𝔣 9 ^ 2 * 𝔣 2 ^ 3 * 𝔣 12 * 𝔣 36 = 𝔣 1 ^ 2 * 𝔣 4 * 𝔣 12 * 𝔣 18 ^ 3 +
      2 * X * 𝔣 1 * 𝔣 9 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 36 ^ 2 := by
  have h1 := represents_euler 1 one_ne_zero
  have h2 := represents_euler 2 two_ne_zero
  have h4 := represents_euler 4 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h12 := represents_euler 12 (by decide)
  have h18 := represents_euler 18 (by decide)
  have h36 := represents_euler 36 (by decide)
  have hc : Represents 2 (fun _ => 2) := by simpa using represents_const 2
  have hleft := (((h9.pow 2).mul (h2.pow 3)).mul h12).mul h36
  have hmain := (((h1.pow 2).mul h4).mul h12).mul (h18.pow 3)
  have hcorr := (((hc.mul represents_X).mul h1).mul h9).mul (h4.pow 2)
  exact hleft.eq_of_eval (hmain.add ((hcorr.mul h6).mul (h36.pow 2))) analytic_polynomial

private lemma hasProd_euler_multiples (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => if k ∣ i + 1 then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (𝔣 k) := by
  let shift (i : ℕ) := k * (i + 1) - 1
  have hshift (i : ℕ) : shift i + 1 = k * (i + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.succ_pos i))
  have hinj : Function.Injective shift := by
    intro i j hij
    have h : shift i + 1 = shift j + 1 := congrArg (· + 1) hij
    rw [hshift, hshift, mul_right_inj' hk, Nat.add_right_cancel_iff] at h
    exact h
  refine (hinj.hasProd_iff ?_).mp ?_
  · intro i hi
    have hnd : ¬ k ∣ i + 1 := by
      rintro ⟨j, hj⟩
      refine hi ⟨j - 1, ?_⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      rw [← Nat.add_right_cancel_iff (n := 1), hshift,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), hj]
    simp [hnd]
  · simpa [Function.comp_def, hshift] using hasProd_qEulerProduct k hk

private lemma regularPartitionCount_generatingFunction :
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) * 𝔣 1 * 𝔣 36 = 𝔣 4 * 𝔣 9 := by
  have hG := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun i => ¬ 4 ∣ i ∧ ¬ 9 ∣ i)
  change HasProd (fun i : ℕ => if ¬ 4 ∣ i + 1 ∧ ¬ 9 ∣ i + 1 then
    ∑' j : ℕ, X ^ ((i + 1) * j) else 1)
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) at hG
  refine ((hG.mul (hasProd_qEulerProduct 1 one_ne_zero)).mul
    (hasProd_euler_multiples 36 (by decide))).unique
    (((hasProd_euler_multiples 4 (by decide)).mul
      (hasProd_euler_multiples 9 (by decide))).congr_fun ?_)
  intro i
  have hboth : 36 ∣ i + 1 ↔ 4 ∣ i + 1 ∧ 9 ∣ i + 1 :=
    ⟨fun h => ⟨dvd_trans (by decide : 4 ∣ 36) h, dvd_trans (by decide : 9 ∣ 36) h⟩,
      fun h => (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [one_mul]
  have hgeom : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simpa only [pow_mul] using WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
      (f := (X : ℤ⟦X⟧) ^ (i + 1)) (by simp)
  by_cases h4 : 4 ∣ i + 1 <;> by_cases h9 : 9 ∣ i + 1 <;> simp [hboth, h4, h9, hgeom]

private lemma euler_ne_zero (k : ℕ) (hk : 1 ≤ k) : 𝔣 k ≠ 0 := by
  intro h
  have hc := constantCoeff_qEulerProduct hk
  rw [h, map_zero] at hc
  exact zero_ne_one hc

private lemma rescale_even_euler (k : ℕ) (hk : k ≠ 0) (he : Even k) :
    rescale (-1) (𝔣 k) = 𝔣 k := by
  rw [qEulerProduct_eq_expand k hk]
  ext n
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_rescale, coeff_expand_mul, pow_mul, he.neg_one_pow,
      one_pow, one_mul]
  · rw [coeff_rescale, coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

private lemma odd_coefficients (a : ℕ → ℤ) :
    mk a - rescale (-1) (mk a) =
      2 * X * expand 2 two_ne_zero (mk fun n => a (2 * n + 1)) := by
  ext n
  rcases n with _ | n
  · rw [mul_assoc, coeff_ofNat_mul, coeff_zero_X_mul, map_sub, coeff_rescale, coeff_mk]
    simp
  · rw [mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, map_sub, coeff_mk, coeff_rescale,
      coeff_mk]
    by_cases hd : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_expand_mul, coeff_mk, (odd_two_mul_add_one m).neg_one_pow]
      ring
    · rw [coeff_expand_of_not_dvd _ _ _ hd]
      have hn : Even (n + 1) := by
        exact Nat.even_add_one.mpr (by simpa [even_iff_two_dvd] using hd)
      rw [hn.neg_one_pow]
      ring

/-- **Generating function of $b_{4,9}$ at odd arguments.** Let $b_{4,9}(n)$ be the number of
partitions of $n$ with no part divisible by $4$ or by $9$, and write $f_k = (q^k; q^k)_\infty$
for the Euler products. In the ring of integer power series in $q$,
$$
f_1^3 f_6 \sum_{n \ge 0} b_{4,9}(2n + 1) q^n = f_2^3 f_3.
$$
Since $f_1$ and $f_6$ have constant term $1$ and are therefore invertible, this says
$\sum_{n \ge 0} b_{4,9}(2n + 1) q^n = f_2^3 f_3 / (f_1^3 f_6)$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 12 (`jis-2025-25.6.1-thm-12`). -/
public theorem regularPartitionCount_four_nine_odd_generatingFunction :
    𝔣 1 ^ 3 * 𝔣 6 * PowerSeries.mk (fun n => (regularPartitionCount 4 9 (2 * n + 1) : ℤ)) =
      𝔣 2 ^ 3 * 𝔣 3
    := by
  let G := mk fun n => (regularPartitionCount 4 9 n : ℤ)
  let O := mk fun n => (regularPartitionCount 4 9 (2 * n + 1) : ℤ)
  have hdissection :
      𝔣 12 * (𝔣 9 * rescale (-1) (𝔣 1) - rescale (-1) (𝔣 9) * 𝔣 1) =
        2 * X * 𝔣 4 * 𝔣 6 * 𝔣 36 := by
    have hcomm : expand 9 (by decide) (rescale (-1) (𝔣 1)) = rescale (-1) (𝔣 9) := by
      rw [← expand_qEulerProduct 9 1 (by decide) one_ne_zero]
      ext n
      by_cases hd : 9 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        simp only [coeff_expand_mul, coeff_rescale, pow_mul, (by decide : (-1 : ℤ) ^ 9 = -1)]
      · simp [coeff_rescale, coeff_expand_of_not_dvd _ _ _ hd]
    have h9 := congrArg (expand 9 (by decide)) rescale_neg_one_qEulerProduct_identity
    simp only [map_mul, map_pow, hcomm,
      expand_qEulerProduct 9 1 (by decide) one_ne_zero,
      expand_qEulerProduct 9 4 (by decide) (by decide),
      expand_qEulerProduct 9 2 (by decide) two_ne_zero] at h9
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (euler_ne_zero 1 (by decide)) (euler_ne_zero 9 (by decide)))
      (euler_ne_zero 4 (by decide))) (euler_ne_zero 36 (by decide)))
    calc
      _ = 𝔣 9 ^ 2 * 𝔣 2 ^ 3 * 𝔣 12 * 𝔣 36 - 𝔣 1 ^ 2 * 𝔣 4 * 𝔣 12 * 𝔣 18 ^ 3 := by
        rw [← rescale_neg_one_qEulerProduct_identity, ← h9]
        ring
      _ = _ := by linear_combination formal_polynomial
  have hG : G * 𝔣 1 * 𝔣 36 = 𝔣 4 * 𝔣 9 := regularPartitionCount_generatingFunction
  have hGs := congrArg (rescale (-1 : ℤ)) hG
  simp only [map_mul, rescale_even_euler 36 (by decide) (by decide),
    rescale_even_euler 4 (by decide) (by decide)] at hGs
  have hpair : (G - rescale (-1) G) * 𝔣 2 ^ 3 * 𝔣 36 =
      𝔣 4 ^ 2 * (𝔣 9 * rescale (-1) (𝔣 1) - rescale (-1) (𝔣 9) * 𝔣 1) := by
    calc
      _ = ((G * 𝔣 1 * 𝔣 36) * rescale (-1) (𝔣 1) -
          (rescale (-1) G * rescale (-1) (𝔣 1) * 𝔣 36) * 𝔣 1) * 𝔣 4 := by
        rw [← rescale_neg_one_qEulerProduct_identity]
        ring
      _ = _ := by rw [hG, hGs]; ring
  have hclear : (G - rescale (-1) G) * 𝔣 2 ^ 3 * 𝔣 12 = 2 * X * 𝔣 4 ^ 3 * 𝔣 6 := by
    apply mul_right_cancel₀ (euler_ne_zero 36 (by decide))
    calc
      _ = ((G - rescale (-1) G) * 𝔣 2 ^ 3 * 𝔣 36) * 𝔣 12 := by ring
      _ = 𝔣 4 ^ 2 * (𝔣 12 *
          (𝔣 9 * rescale (-1) (𝔣 1) - rescale (-1) (𝔣 9) * 𝔣 1)) := by rw [hpair]; ring
      _ = _ := by rw [hdissection]; ring
  rw [odd_coefficients] at hclear
  have h2ne : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at hc
    exact (by decide : (2 : ℤ) ≠ 0) hc
  have htwo : 𝔣 2 ^ 3 * 𝔣 12 * expand 2 two_ne_zero O = 𝔣 4 ^ 3 * 𝔣 6 := by
    apply mul_left_cancel₀ (mul_ne_zero h2ne X_ne_zero)
    calc
      _ = (2 * X * expand 2 two_ne_zero O) * 𝔣 2 ^ 3 * 𝔣 12 := by ring
      _ = _ := by simpa only [mul_assoc] using hclear
  have hexpand : expand 2 two_ne_zero (𝔣 1 ^ 3 * 𝔣 6 * O) =
      expand 2 two_ne_zero (𝔣 2 ^ 3 * 𝔣 3) := by
    simpa only [map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide)] using htwo
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (2 * n)) hexpand

end

end MetaMathlibExt
