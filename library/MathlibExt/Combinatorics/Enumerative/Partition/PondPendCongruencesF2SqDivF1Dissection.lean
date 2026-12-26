/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# The 3-dissection of `f₂² / f₁`

The analytic three-dissection transfers to integer power series after clearing its
Euler-product denominators. The proof uses convergent series substitution, the Cauchy
product, and uniqueness of `q`-expansion coefficients.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999), Lemma 10
(`jis-2024-24.4.7-lem-10`).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private lemma hasSum_expand (F : ℂ⟦X⟧) (k : ℕ) (hk : k ≠ 0) (q a : ℂ)
    (h : HasSum (fun n : ℕ ↦ coeff n F * (q ^ k) ^ n) a) :
    HasSum (fun n : ℕ ↦ coeff n (expand k hk F) * q ^ n) a := by
  have hi : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, coeff_expand_mul, pow_mul] using h
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]
private lemma pochhammer_ne_zero (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    QPochhammer.qPochhammerInfRaw a q ≠ 0 := by
  rw [QPochhammer.qPochhammerInfRaw_eq_tprod]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n hn
    have he : a * q ^ n = 1 := by
      have he : 1 - a * q ^ n = 0 := by
        simpa only [← sub_eq_add_neg] using hn
      exact (sub_eq_zero.mp he).symm
    have hb : ‖a * q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a)
        (pow_le_one₀ (norm_nonneg q) hq.le)) ha
    simp [he] at hb
  · simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
private lemma analytic_identity (q : ℂ) (hq : ‖q‖ < 1) :
    eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) * eulerFunction (q ^ 9) *
        eulerFunction (q ^ 18) =
      eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 +
        q * eulerFunction q * eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3 := by
  have hp (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hn (k : ℕ) (hk : k ≠ 0) := pochhammer_ne_zero (q ^ k) (q ^ k) (hp k hk) (hp k hk)
  have hd := ramanujanPsi_three_dissection q hq
  field_simp [pochhammer_ne_zero q q hq hq, hn 3 (by decide), hn 9 (by decide), hn 18 (by decide),
    pow_one] at hd
  simp only [QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 2 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 3 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 6 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 9 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hp 18 (by decide))] at hd
  linear_combination hd

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **3-dissection of $f_2^2 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2^2 f_3 f_9 f_{18} = f_1 f_6 f_9^3 + q f_1 f_3 f_{18}^3$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3 f_9 f_{18}$ shows that this is equivalent to
$f_2^2 / f_1 = f_6 f_9^2 / (f_3 f_{18}) + q f_{18}^2 / f_9$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 10 (`jis-2024-24.4.7-lem-10`). -/
public theorem f2_sq_div_f1_dissection :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 =
      𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3
      + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3
    := by
  let ι := Int.castRingHom ℂ
  let F (k : ℕ) := map ι (𝔣 k)
  let E (k : ℕ) (τ : UpperHalfPlane) := eulerFunction (Function.Periodic.qParam 1 τ ^ k)
  have he (k : ℕ) (hk : k ≠ 0) (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ ↦ coeff n (F k) * Function.Periodic.qParam 1 τ ^ n) (E k τ) := by
    have hq := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hkq : ‖Function.Periodic.qParam 1 τ ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq hk
    change HasSum (fun n : ℕ ↦ coeff n (map (Int.castRingHom ℂ) (𝔣 k)) *
      Function.Periodic.qParam 1 τ ^ n) (E k τ)
    rw [qEulerProduct_eq_expand k hk, map_expand]
    apply hasSum_expand _ k hk _ _
    refine (hasSum_eulerFunction_pentagonalSeries hkq).congr_fun fun n ↦ ?_
    rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hn
      simp [Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  let hm := ModularCurve.hasSum_qParam_mul 1 one_pos
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  have h9 := he 9 (by decide)
  have h18 := he 18 (by decide)
  have hl := hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ h2 h2) h3) h9) h18
  have hr := hm _ _ _ _ (hm _ _ _ _ (he 1 one_ne_zero) (he 6 (by decide)))
    (hm _ _ _ _ (hm _ _ _ _ h9 h9) h9)
  have hx (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ ↦ coeff n (X : ℂ⟦X⟧) * Function.Periodic.qParam 1 τ ^ n)
        (Function.Periodic.qParam 1 τ) := by
    simpa +contextual [coeff_X, apply_ite, ite_mul] using
      hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 τ)
  have hc := hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ hx (he 1 one_ne_zero)) h3)
    (hm _ _ _ _ (hm _ _ _ _ h18 h18) h18)
  let L := F 2 ^ 2 * F 3 * F 9 * F 18
  let R := F 1 * F 6 * F 9 ^ 3 + X * F 1 * F 3 * F 18 ^ 3
  have hz (τ : UpperHalfPlane) :
      HasSum (fun n : ℕ ↦ coeff n (L - R) * Function.Periodic.qParam 1 τ ^ n) (0 : ℂ) := by
    let q : ℂ := Function.Periodic.qParam 1 τ
    have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
    have hv : E 2 τ ^ 2 * E 3 τ * E 9 τ * E 18 τ =
        E 1 τ * E 6 τ * E 9 τ ^ 3 + q * E 1 τ * E 3 τ * E 18 τ ^ 3 := by
      simpa only [E, pow_one] using analytic_identity q hq
    have hL : HasSum (fun n : ℕ ↦ coeff n L * q ^ n)
        (E 2 τ ^ 2 * E 3 τ * E 9 τ * E 18 τ) := by
      simpa only [L, pow_two] using hl τ
    have hR : HasSum (fun n : ℕ ↦ coeff n R * q ^ n)
        (E 1 τ * E 6 τ * E 9 τ ^ 3 + q * E 1 τ * E 3 τ * E 18 τ ^ 3) := by
      simpa only [R, pow_succ, pow_zero, one_mul, mul_one, map_add, add_mul] using (hr τ).add (hc τ)
    simpa only [map_sub, sub_mul, hv, sub_self] using hL.sub hR
  have hzero : UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ) = 0 := by
    simp only [UpperHalfPlane.cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
  have hcusp : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ)) 0 := by
    rw [hzero]
    simpa only [Pi.zero_def] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) 0)
  have hLR : L = R := by
    apply sub_eq_zero.mp
    ext n
    have h := UpperHalfPlane.qExpansion_coeff_unique (f := (0 : C(UpperHalfPlane, ℂ))) one_pos
      (by simpa only [ContinuousMap.coe_zero] using hcusp)
      (by simpa only [smul_eq_mul, ContinuousMap.zero_apply] using hz) n
    simpa only [ContinuousMap.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] using h
  apply map_injective ι Int.cast_injective
  simpa only [map_mul, map_pow, map_add, map_X, F, L, R] using hLR

end

end MetaMathlibExt
