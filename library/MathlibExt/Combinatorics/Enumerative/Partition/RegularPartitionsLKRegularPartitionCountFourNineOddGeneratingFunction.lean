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
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.NumberTheory.ModularForms.QParamProduct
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

open QPochhammer UpperHalfPlane

private lemma analytic_polynomial (q : ℂ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    let E := fun k : ℕ => qPochhammerInfRaw (q ^ k) (q ^ k)
    E 2 ^ 3 * E 12 * E 36 * E 9 ^ 2 - E 4 * E 12 * E 18 ^ 3 * E 1 ^ 2 -
      2 * q * E 4 ^ 2 * E 6 * E 36 ^ 2 * E 1 * E 9 = 0 := by
  let E := fun k : ℕ => qPochhammerInfRaw (q ^ k) (q ^ k)
  change E 2 ^ 3 * E 12 * E 36 * E 9 ^ 2 - E 4 * E 12 * E 18 ^ 3 * E 1 ^ 2 -
    2 * q * E 4 ^ 2 * E 6 * E 36 ^ 2 * E 1 * E 9 = 0
  have small (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h hk
  have ne (k : ℕ) (hk : k ≠ 0) : E k ≠ 0 := by
    dsimp only [E]
    rw [qPochhammerInfRaw_eq_eulerFunction (small k hk), eulerFunction_eq_tprod (small k hk)]
    simp_rw [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro n he
      have he' : (q ^ k) ^ (n + 1) = 1 := by linear_combination -he
      have hn := pow_lt_one₀ (norm_nonneg (q ^ k)) (small k hk) (Nat.succ_ne_zero n)
      rwa [← norm_pow, he', norm_one, lt_self_iff_false] at hn
    · simpa [pow_succ, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg (q ^ k)) (small k hk)).mul_right ‖q ^ k‖
  have hp := ramanujanPsi_three_dissection q h
  have hn := ramanujanPsi_neg_dissection q h
  have hu := ramanujanPsi_three_dissection (q ^ 2) (small 2 two_ne_zero)
  have ht := eulerFunction_sq_mul_three_dissection (pow_ne_zero 2 hq) (small 2 two_ne_zero)
  simp only [← pow_mul] at hu ht
  simp only [← qPochhammerInfRaw_eq_eulerFunction (small 2 two_ne_zero),
    ← qPochhammerInfRaw_eq_eulerFunction (small 4 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (small 6 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (small 12 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (small 18 (by decide)),
    ← qPochhammerInfRaw_eq_eulerFunction (small 36 (by decide))] at ht
  replace hp : E 2 ^ 2 / E 1 = E 6 * E 9 ^ 2 / (E 3 * E 18) + q * E 18 ^ 2 / E 9 := by
    simpa only [E, pow_one] using hp
  replace hn : E 1 * E 4 / E 2 = E 3 * E 12 * E 18 ^ 5 /
      (E 6 ^ 2 * E 9 ^ 2 * E 36 ^ 2) - q * E 9 * E 36 / E 18 := by
    simpa only [E, pow_one] using hn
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

private lemma qEulerProduct_hasSum (k : ℕ) (hk : k ≠ 0) (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((coeff n (qEulerProduct k) : ℤ) : ℂ) * q ^ n)
      (qPochhammerInfRaw (q ^ k) (q ^ k)) := by
  have hsmall : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  rw [qPochhammerInfRaw_eq_eulerFunction hsmall, qEulerProduct_eq_expand k hk]
  have hinj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (hinj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hsmall).congr_fun fun n => ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma formal_polynomial
    (ha : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      let E := fun k : ℕ => qPochhammerInfRaw (q ^ k) (q ^ k)
      E 2 ^ 3 * E 12 * E 36 * E 9 ^ 2 - E 4 * E 12 * E 18 ^ 3 * E 1 ^ 2 -
        2 * q * E 4 ^ 2 * E 6 * E 36 ^ 2 * E 1 * E 9 = 0) :
    qEulerProduct 9 ^ 2 * qEulerProduct 2 ^ 3 * qEulerProduct 12 * qEulerProduct 36 -
      qEulerProduct 1 ^ 2 * qEulerProduct 4 * qEulerProduct 12 * qEulerProduct 18 ^ 3 -
        2 * (X * qEulerProduct 1 * qEulerProduct 9 * qEulerProduct 4 ^ 2 *
          qEulerProduct 6 * qEulerProduct 36 ^ 2) = 0 := by
  let E := fun k : ℕ => map (Int.castRingHom ℂ) (qEulerProduct k)
  let e := fun (k : ℕ) (τ : ℍ) =>
    qPochhammerInfRaw ((Function.Periodic.qParam 1 τ) ^ k) ((Function.Periodic.qParam 1 τ) ^ k)
  have hs (k : ℕ) (hk : k ≠ 0) : ∀ τ : ℍ,
      HasSum (fun n : ℕ => coeff n (E k) * Function.Periodic.qParam 1 τ ^ n) (e k τ) := by
    intro τ
    simpa [E, e, coeff_map, Int.castRingHom] using qEulerProduct_hasSum k hk
      (Function.Periodic.qParam 1 τ) (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have hs2 (k : ℕ) (hk : k ≠ 0) : ∀ τ : ℍ,
      HasSum (fun n : ℕ => coeff n (E k ^ 2) * Function.Periodic.qParam 1 τ ^ n) (e k τ ^ 2) := by
    simpa only [pow_two] using ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ (hs k hk) (hs k hk)
  have hs3 (k : ℕ) (hk : k ≠ 0) : ∀ τ : ℍ,
      HasSum (fun n : ℕ => coeff n (E k ^ 3) * Function.Periodic.qParam 1 τ ^ n) (e k τ ^ 3) := by
    simpa only [pow_succ] using ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
      (hs2 k hk) (hs k hk)
  have hx : ∀ τ : ℍ,
      HasSum (fun n : ℕ => coeff n (X : ℂ⟦X⟧) * Function.Periodic.qParam 1 τ ^ n)
        (Function.Periodic.qParam 1 τ) := by
    intro τ
    simpa +contextual [coeff_X, apply_ite, ite_mul] using
      hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 τ)
  have hL := ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
    (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
      (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ (hs2 9 (by decide)) (hs3 2 (by decide)))
      (hs 12 (by decide))) (hs 36 (by decide))
  have hA := ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
    (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
      (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ (hs2 1 (by decide)) (hs 4 (by decide)))
      (hs 12 (by decide))) (hs3 18 (by decide))
  have hB := ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
    (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
      (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
        (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _
          (ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ hx (hs 1 (by decide)))
          (hs 9 (by decide))) (hs2 4 (by decide))) (hs 6 (by decide))) (hs2 36 (by decide))
  let F := E 9 ^ 2 * E 2 ^ 3 * E 12 * E 36 - E 1 ^ 2 * E 4 * E 12 * E 18 ^ 3 -
    2 * (X * E 1 * E 9 * E 4 ^ 2 * E 6 * E 36 ^ 2)
  have hf : ∀ τ : ℍ,
      HasSum (fun n : ℕ => coeff n F * Function.Periodic.qParam 1 τ ^ n) 0 := by
    intro τ
    have he : e 9 τ ^ 2 * e 2 τ ^ 3 * e 12 τ * e 36 τ -
        e 1 τ ^ 2 * e 4 τ * e 12 τ * e 18 τ ^ 3 -
        2 * (Function.Periodic.qParam 1 τ * e 1 τ * e 9 τ * e 4 τ ^ 2 *
          e 6 τ * e 36 τ ^ 2) = 0 := by
      dsimp only [e]
      linear_combination ha (Function.Periodic.qParam 1 τ)
        (Function.Periodic.qParam_ne_zero _) (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    have hsum := ((hL τ).sub (hA τ)).sub ((hB τ).mul_left 2)
    rw [he] at hsum
    simpa only [F, map_sub, coeff_ofNat_mul, sub_mul, mul_assoc] using hsum
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  have hF : F = 0 := by
    have hh := hasFPowerSeriesOnBall_cuspFunction (c := fun n => coeff n F) one_pos han
      (by simpa only [smul_eq_mul, Pi.zero_apply] using hf)
    rw [hzero] at hh
    have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
    ext n
    have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ)
      (c := fun n => coeff n F) n).mp (congrFun hz n)
    simpa using hc
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simpa only [map_sub, map_mul, map_pow, map_ofNat, map_X, map_zero, E, F] using hF

private lemma hasProd_euler (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) (𝔣 k) := by
  have hcont : Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
    · simp [coeff_expand, hd]
  rw [qEulerProduct_eq_expand k hk]
  simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul] using
    (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) hcont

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
  · simpa [Function.comp_def, hshift] using hasProd_euler k hk

private lemma regularPartitionCount_generatingFunction :
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) * 𝔣 1 * 𝔣 36 = 𝔣 4 * 𝔣 9 := by
  have hG := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ
    (fun i => ¬ 4 ∣ i ∧ ¬ 9 ∣ i)
  change HasProd (fun i : ℕ => if ¬ 4 ∣ i + 1 ∧ ¬ 9 ∣ i + 1 then
    ∑' j : ℕ, X ^ ((i + 1) * j) else 1)
    (mk fun n => (regularPartitionCount 4 9 n : ℤ)) at hG
  refine ((hG.mul (hasProd_euler 1 one_ne_zero)).mul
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
    have hp := formal_polynomial analytic_polynomial
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (euler_ne_zero 1 (by decide)) (euler_ne_zero 9 (by decide)))
      (euler_ne_zero 4 (by decide))) (euler_ne_zero 36 (by decide)))
    calc
      _ = 𝔣 9 ^ 2 * 𝔣 2 ^ 3 * 𝔣 12 * 𝔣 36 - 𝔣 1 ^ 2 * 𝔣 4 * 𝔣 12 * 𝔣 18 ^ 3 := by
        rw [← rescale_neg_one_qEulerProduct_identity, ← h9]
        ring
      _ = _ := by linear_combination hp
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
