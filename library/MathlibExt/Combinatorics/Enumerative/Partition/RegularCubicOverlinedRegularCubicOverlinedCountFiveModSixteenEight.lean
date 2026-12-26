/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined
import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreeModEighteenTwelve
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Congruences modulo 16, 8 and 6 for regular cubic partitions

The two-dissection of the level-five Euler quotient identifies its odd coefficients.
Prime-power Euler-product congruences and the reciprocal fourth-power dissection
then give the congruences modulo 16 and 8.

For the prime-power progressions, Gauss's triangular series and Euler's pentagonal
series give a signed representation count for the form $x^2 + 3y^2$. At primes
where $-3$ is a nonsquare, dividing both coordinates by the prime gives the
recursion. Taking indices $4n+2$ in the first progression gives the second series.
For the level-three congruences modulo six the same descent applies with two
pentagonal factors, so their signs cancel.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular
Cubic Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101,
Theorem 9, eqs. (64)–(67), and Corollary 3, eqs. (76), (77).
-/

open PowerSeries

namespace MetaMathlibExt

open QPochhammer

@[expose] public section

local notation "𝔣" => qEulerProduct

private noncomputable abbrev E (q : ℂ) (k : ℕ) := eulerFunction (q ^ k)

private lemma E_ne {q : ℂ} (h : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0 := by decide) :
    E q k ≠ 0 := by
  have hp : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h hk
  rw [E, eulerFunction_eq_tprod hp]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n
    have hn : (q ^ k) ^ (n + 1) ≠ 1 := by
      apply ne_of_apply_ne norm
      simpa only [norm_pow, norm_one] using
        (ne_of_lt (pow_lt_one₀ (norm_nonneg (q ^ k)) hp (Nat.succ_ne_zero n)))
    simpa only [sub_eq_add_neg] using sub_ne_zero.mpr hn.symm
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg (q ^ k)) hp).mul_right ‖q ^ k‖

private noncomputable def factors (s q : ℂ) (d r : ℕ) : ℂ :=
  qPochhammerInfRaw (-s * q ^ r) (q ^ d)

private lemma factors_prod {s q : ℂ} (h : ‖q‖ < 1) (d r : ℕ) (hd : d ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 + s * q ^ (d * n + r)) (factors s q d r) := by
  simpa [factors, qPochhammerInf, pow_add, pow_mul, mul_comm, mul_left_comm,
    mul_assoc, sub_eq_add_neg] using hasProd_qPochhammerInf (-s * q ^ r) (q ^ d)
      (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h hd))

private lemma factors_split {s q : ℂ} (h : ‖q‖ < 1) (d r : ℕ) (hd : d ≠ 0) :
    factors s q d r = ∏ i : Fin 5, factors s q (5 * d) (d * i.val + r) := by
  simpa [factors, pow_add, pow_mul, mul_comm, mul_left_comm, mul_assoc] using
    qPochhammerInfRaw_split (-s * q ^ r) (q ^ d)
      (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h hd)) 5

private lemma factors_pow (s q : ℂ) (k d r : ℕ) :
    factors s (q ^ k) d r = factors s q (k * d) (k * r) := by
  simp [factors, pow_mul]

private lemma theta_factors {s q : ℂ} (hs : s = 1 ∨ s = -1) (h : ‖q‖ < 1)
    (a b : ℕ) (hd : a + b ≠ 0) :
    ramanujanThetaRaw (s * q ^ a) (s * q ^ b) =
      E q (a + b) * factors s q (a + b) a * factors s q (a + b) b := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hp : s * q ^ a * (s * q ^ b) = q ^ (a + b) := by
    rw [pow_add]
    linear_combination q ^ a * q ^ b * hs2
  have hn : ‖q ^ (a + b)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h hd
  have he : qPochhammerInfRaw (q ^ (a + b)) (q ^ (a + b)) = E q (a + b) := by
    rw [qPochhammerInfRaw_eq_tprod, E, eulerFunction_eq_tprod hn]
    simp only [pow_succ']
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (hp ▸ hn), hp, he]
  simp only [factors, neg_mul]

private noncomputable abbrev U (q : ℂ) :=
  ramanujanThetaRaw (q ^ 1) (q ^ 4) * ramanujanThetaRaw (q ^ 2) (q ^ 3)

private noncomputable abbrev V (q : ℂ) :=
  ramanujanThetaRaw (q ^ 1) (q ^ 9) * ramanujanThetaRaw (q ^ 3) (q ^ 7)

private lemma all_plus {q : ℂ} (h : ‖q‖ < 1) :
    factors 1 q 1 1 = E q 2 / E q 1 := by
  have hp := (hasProd_eulerFunction h).mul (factors_prod (s := 1) h 1 1 one_ne_zero)
  have he : E q 1 * factors 1 q 1 1 = E q 2 := by
    simp only [E, pow_one]
    apply hp.unique
    apply (hasProd_eulerFunction
      (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h two_ne_zero))).congr_fun
    intro n
    simp only [one_mul, ← pow_mul]
    ring
  field_simp [(by simpa only [E, pow_one] using E_ne h 1), E_ne h 1]
  linear_combination he

private lemma odd_plus {q : ℂ} (h : ‖q‖ < 1) :
    factors 1 q 2 1 = E q 2 ^ 2 / (E q 1 * E q 4) := by
  have hs := qPochhammerInfRaw_split (-q) q h 2
  have he : factors 1 q 1 1 = factors 1 q 2 1 * factors 1 (q ^ 2) 1 1 := by
    simpa [factors, Fin.prod_univ_succ, pow_succ] using hs
  rw [all_plus h,
    all_plus (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h two_ne_zero))] at he
  simp only [E, ← pow_mul, Nat.reduceMul] at he
  dsimp only [E]
  simp only [pow_one]
  field_simp [(by simpa only [E, pow_one] using E_ne h 1), E_ne h 2, E_ne h 4] at he ⊢
  linear_combination -he

private lemma U_plus {q : ℂ} (h : ‖q‖ < 1) :
    U q = E q 5 ^ 3 * E q 2 / (E q 1 * E q 10) := by
  have hp : U q * factors 1 (q ^ 5) 1 1 = E q 5 ^ 2 * factors 1 q 1 1 := by
    rw [U]
    have t1 := theta_factors (.inl rfl) h 1 4 (by decide)
    have t2 := theta_factors (.inl rfl) h 2 3 (by decide)
    simp only [one_mul] at t1 t2
    rw [t1, t2, factors_pow,
      factors_split h 1 1 one_ne_zero]
    simp [Fin.prod_univ_succ]
    ring
  rw [all_plus (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h (by decide))),
    all_plus h] at hp
  simp only [E, ← pow_mul, Nat.reduceMul] at hp ⊢
  field_simp [(by simpa only [E, pow_one] using E_ne h 1), E_ne h 1, E_ne h 5, E_ne h 10] at hp ⊢
  linear_combination hp

private lemma V_plus {q : ℂ} (h : ‖q‖ < 1) :
    V q = E q 2 ^ 2 * E q 5 * E q 20 / (E q 1 * E q 4) := by
  have hp : V q * factors 1 (q ^ 5) 2 1 = E q 10 ^ 2 * factors 1 q 2 1 := by
    rw [V]
    have t1 := theta_factors (.inl rfl) h 1 9 (by decide)
    have t2 := theta_factors (.inl rfl) h 3 7 (by decide)
    simp only [one_mul] at t1 t2
    rw [t1, t2, factors_pow,
      factors_split h 2 1 two_ne_zero]
    simp [Fin.prod_univ_succ]
    ring
  rw [odd_plus (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h (by decide))),
    odd_plus h] at hp
  simp only [E, ← pow_mul, Nat.reduceMul] at hp ⊢
  field_simp [(by simpa only [E, pow_one] using E_ne h 1), E_ne h 1, E_ne h 4,
    E_ne h 5, E_ne h 20] at hp ⊢
  exact mul_right_cancel₀ (pow_ne_zero 2 (E_ne h 10)) (by linear_combination hp)

private lemma V_dissection {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    V q = U (q ^ 4) + q * V (q ^ 2) := by
  have hp : q * q ^ 9 = q ^ 3 * q ^ 7 := by ring
  have ht := ramanujanTheta_mul_of_mul_eq hq
    (by simpa only [← pow_succ', ← norm_pow] using
      ((norm_pow q _).symm ▸
        pow_lt_one₀ (norm_nonneg q) h (by decide : (10 : ℕ) ≠ 0))) hp
  simp only [U, V, ← pow_mul, pow_one] at ht ⊢
  convert ht using 2 <;> field_simp

private lemma quotient_dissection {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    E q 5 * E q 2 ^ 3 * E q 8 * E q 20 * E q 40 =
      E q 1 * (E q 2 * E q 8 ^ 2 * E q 20 ^ 3 +
        q * E q 4 ^ 3 * E q 10 * E q 40 ^ 2) := by
  have hp := V_dissection hq h
  rw [V_plus h, U_plus (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h (by decide))),
    V_plus (((norm_pow q _).symm ▸ pow_lt_one₀ (norm_nonneg q) h two_ne_zero))] at hp
  simp only [E, ← pow_mul, Nat.reduceMul] at hp
  dsimp only [E]
  simp only [pow_one]
  field_simp [(by simpa only [E, pow_one] using E_ne h 1), E_ne h 2, E_ne h 4, E_ne h 8,
    E_ne h 40] at hp
  linear_combination hp

open Function UpperHalfPlane ModularForm

local notation "𝕢" => Function.Periodic.qParam 1

private theorem level_five_dissection :
    𝔣 5 * 𝔣 2 ^ 3 * 𝔣 8 * 𝔣 20 * 𝔣 40 =
      𝔣 1 * (𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3 + X * 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2) := by
  let ι := Int.castRingHom ℂ
  let A (k : ℕ) := map ι (𝔣 k)
  let f (k : ℕ) (τ : ℍ) := E (𝕢 τ) k
  have hs (k : ℕ) (hk : k ≠ 0) : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ coeff n (A k) * 𝕢 τ ^ n) (f k τ) := by
    intro τ
    have hp : ‖𝕢 τ ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hk
    change HasSum (fun n : ℕ ↦ coeff n (map ι (𝔣 k)) * 𝕢 τ ^ n) (E (𝕢 τ) k)
    rw [qEulerProduct_eq_expand k hk]
    have inj := mul_right_injective₀ hk
    apply (inj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries hp).congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, coeff_map, coeff_expand_mul, pow_mul]
      congr 1
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨m, rfl⟩ := hn
        simp [coeff_pentagonalSeries_pentagonal, ι, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hn]
    · intro n hn
      have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
      simp [coeff_expand_of_not_dvd _ _ _ hd]
  let M := ModularCurve.hasSum_qParam_mul 1 one_pos
  have hsquare (k : ℕ) (hk : k ≠ 0) : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ coeff n (A k ^ 2) * 𝕢 τ ^ n) (f k τ ^ 2) := by
    simpa only [pow_two] using M (A k) (A k) (f k) (f k) (hs k hk) (hs k hk)
  have hcube (k : ℕ) (hk : k ≠ 0) : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ coeff n (A k ^ 3) * 𝕢 τ ^ n) (f k τ ^ 3) := by
    simpa only [pow_succ] using
      M (A k ^ 2) (A k) (fun τ ↦ f k τ ^ 2) (f k) (hsquare k hk) (hs k hk)
  have hx : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ coeff n (X : ℂ⟦X⟧) * 𝕢 τ ^ n) (𝕢 τ) := by
    intro τ
    simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)
  have hl := M _ _ _ _ (M _ _ _ _ (M _ _ _ _ (M _ _ _ _
    (hs 5 (by decide)) (hcube 2 two_ne_zero)) (hs 8 (by decide)))
      (hs 20 (by decide))) (hs 40 (by decide))
  have hm := M _ _ _ _ (M _ _ _ _ (hs 2 two_ne_zero)
    (hsquare 8 (by decide))) (hcube 20 (by decide))
  have ho := M _ _ _ _ (M _ _ _ _ (M _ _ _ _ hx
    (hcube 4 (by decide))) (hs 10 (by decide))) (hsquare 40 (by decide))
  have hr := M (A 1)
    (A 2 * A 8 ^ 2 * A 20 ^ 3 + X * A 4 ^ 3 * A 10 * A 40 ^ 2) (f 1)
    (fun τ ↦ f 2 τ * f 8 τ ^ 2 * f 20 τ ^ 3 + 𝕢 τ * f 4 τ ^ 3 * f 10 τ * f 40 τ ^ 2)
    (hs 1 one_ne_zero) (fun τ ↦ by
      simpa only [map_add, add_mul] using (hm τ).add (ho τ))
  let D := 𝔣 5 * 𝔣 2 ^ 3 * 𝔣 8 * 𝔣 20 * 𝔣 40 -
    𝔣 1 * (𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3 + X * 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2)
  have hz : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (D.coeff n : ℂ) • 𝕢 τ ^ n) (0 : ℂ) := by
    intro τ
    have he := quotient_dissection (Periodic.qParam_ne_zero _)
      (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa only [D, A, f, ← map_X ι, ← map_mul, ← map_pow, ← map_add, coeff_map, ι,
      Int.coe_castRingHom, map_sub, Int.cast_sub, smul_eq_mul, sub_mul, he,
      sub_self] using (hl τ).sub (hr τ)
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have ha : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  have hn := UpperHalfPlane.qExpansion_coeff_unique (f := (0 : C(ℍ, ℂ))) one_pos ha hz n
  have hn' : (D.coeff n : ℂ) = 0 := by simpa [qExpansion_zero] using hn
  simpa [D] using (Int.cast_eq_zero.mp hn')

private theorem unit_euler (k : ℕ) (hk : 0 < k) : IsUnit (𝔣 k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

private theorem inverse_map {R : Type*} [CommRing R] (F : ℤ⟦X⟧)
    (φ : ℤ⟦X⟧ →+* R⟦X⟧) (hF : constantCoeff F = 1)
    (hφ : constantCoeff (φ F) = 1) :
    φ (invOfUnit F 1) = invOfUnit (φ F) 1 := by
  have hu : IsUnit (φ F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hφ]
    exact isUnit_one
  apply hu.mul_left_cancel
  rw [← map_mul, mul_invOfUnit F 1 hF, map_one, mul_invOfUnit (φ F) 1 hφ]

private theorem twist_even (k : ℕ) (hk : k ≠ 0) :
    rescale (-1 : ℤ) (𝔣 (2 * k)) = 𝔣 (2 * k) := by
  ext n
  rw [coeff_rescale, qEulerProduct_eq_expand (2 * k) (Nat.mul_ne_zero two_ne_zero hk)]
  by_cases hn : 2 * k ∣ n
  · obtain ⟨m, rfl⟩ := hn
    simp [pow_mul, mul_assoc]
  · simp [coeff_expand_of_not_dvd _ _ _ hn]

private noncomputable def F : ℤ⟦X⟧ :=
  𝔣 2 ^ 2 * 𝔣 10 ^ 2 * invOfUnit (𝔣 1 ^ 4) 1

private theorem F_equation : 𝔣 1 ^ 4 * F = 𝔣 2 ^ 2 * 𝔣 10 ^ 2 := by
  have hc : constantCoeff (𝔣 1 ^ 4) = 1 := by
    simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 1)]
  dsimp [F]
  rw [mul_comm (𝔣 1 ^ 4), mul_assoc, invOfUnit_mul _ _ hc, mul_one]

private theorem odd_coeff (n : ℕ) :
    regularCubicOverlinedCount 5 (2 * n + 1) = 2 * coeff n F := by
  let A := regularCubicOverlinedSeries 5
  let D := 𝔣 2 ^ 3 * 𝔣 8 * 𝔣 20 * 𝔣 40
  let P := 𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3
  let Q := 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2
  let H := expand 2 two_ne_zero F
  have hm : mk (regularCubicOverlinedCount 5) = A := by
    ext k
    simp only [coeff_mk, regularCubicOverlinedCount, A]
  have hg : 𝔣 1 ^ 2 * 𝔣 4 * 𝔣 10 * A = 𝔣 2 * 𝔣 5 ^ 2 * 𝔣 20 :=
    by simpa only [Nat.reduceMul, hm] using
      regularCubicOverlinedCount_generatingFunction (l := 5) (by decide)
  have hd : 𝔣 5 * D = 𝔣 1 * (P + X * Q) := by
    simpa only [D, P, Q, mul_assoc] using level_five_dissection
  have he : D ^ 2 * 𝔣 4 * 𝔣 10 * A = 𝔣 2 * 𝔣 20 * (P + X * Q) ^ 2 := by
    apply ((unit_euler 1 (by decide)).pow 2).mul_left_cancel
    linear_combination D ^ 2 * hg + 𝔣 2 * 𝔣 20 * congrArg (· ^ 2) hd
  have t2 := twist_even 1 one_ne_zero
  have t4 := twist_even 2 two_ne_zero
  have t8 := twist_even 4 (by decide)
  have t10 := twist_even 5 (by decide)
  have t20 := twist_even 10 (by decide)
  have t40 := twist_even 20 (by decide)
  norm_num only [Nat.reduceMul] at t2 t4 t8 t10 t20 t40
  have ht := congrArg (rescale (-1 : ℤ)) he
  simp only [D, P, Q, map_mul, map_pow, map_add, t2, t4, t8, t10,
    t20, t40, rescale_neg_one_X] at ht
  have hH : 𝔣 2 ^ 4 * H = 𝔣 4 ^ 2 * 𝔣 20 ^ 2 := by
    simpa only [H, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
      expand_qEulerProduct 2 10 two_ne_zero (by decide), Nat.reduceMul] using
      congrArg (expand 2 two_ne_zero) F_equation
  have hdH : D ^ 2 * 𝔣 4 * 𝔣 10 * H = 𝔣 2 * 𝔣 20 * P * Q := by
    dsimp only [D, P, Q]
    linear_combination 𝔣 2 ^ 2 * 𝔣 4 * 𝔣 8 ^ 2 * 𝔣 10 * 𝔣 20 ^ 2 * 𝔣 40 ^ 2 * hH
  have hu : IsUnit (D ^ 2 * 𝔣 4 * 𝔣 10) := by
    dsimp only [D]
    exact (((((unit_euler 2 (by decide)).pow 3).mul (unit_euler 8 (by decide))).mul
      (unit_euler 20 (by decide))).mul (unit_euler 40 (by decide))).pow 2 |>.mul
      (unit_euler 4 (by decide)) |>.mul (unit_euler 10 (by decide))
  have ha : A - rescale (-1 : ℤ) A = 4 * X * H := by
    apply hu.mul_left_cancel
    dsimp only [D, P, Q] at he hdH ⊢
    linear_combination he - ht - 4 * X * hdH
  have hn : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hc := congrArg (coeff (2 * n + 1)) ha
  simp only [map_sub, coeff_rescale, hn.neg_one_pow, neg_one_mul, sub_neg_eq_add,
    mul_assoc, coeff_ofNat_mul, X_mul, coeff_succ_mul_X, H, coeff_expand_mul] at hc
  change coeff (2 * n + 1) A = 2 * coeff n F
  omega

private theorem reduce_two_pow (k s : ℕ) (hk : 0 < k) (hs : 0 < s) :
    (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 k) ^ (2 ^ s) =
      (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 (k * 2 ^ s)) := by
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
  simpa only [Nat.sub_self, zero_pow, pow_zero, mul_one, zero_add, pow_one] using
    qEulerProduct_iterated_primePower_congruence 2 s k s 1 Nat.prime_two hk hs
      (by decide) le_rfl n

private theorem F_mod_four :
    (PowerSeries.map (Int.castRingHom (ZMod 4))) F =
      (PowerSeries.map (Int.castRingHom (ZMod 4))) (𝔣 10 ^ 2) := by
  have he : (PowerSeries.map (Int.castRingHom (ZMod 4))) (𝔣 1) ^ 4 =
      (PowerSeries.map (Int.castRingHom (ZMod 4))) (𝔣 2) ^ 2 := by
    simpa only [Nat.reduceMul] using map_qEulerProduct_pow_mul_four_zmod_four 1 1 (by decide)
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) F_equation
  simp only [map_mul, map_pow] at h ⊢
  apply (((unit_euler 1 (by decide)).pow 4).map
    (PowerSeries.map (Int.castRingHom (ZMod 4)))).mul_left_cancel
  simpa only [map_pow, he] using h

private theorem F_mod_four_coeff (m : ℕ) (hm : ¬ 10 ∣ m) : (4 : ℤ) ∣ coeff m F := by
  have hc := congrArg (coeff m) F_mod_four
  have he : coeff m (𝔣 10 ^ 2) = 0 := by
    rw [qEulerProduct_eq_expand 10 (by decide), ← map_pow]
    exact coeff_expand_of_not_dvd _ _ _ hm
  simp only [coeff_map, Int.coe_castRingHom, he, Int.cast_zero] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

private noncomputable def L : ℤ⟦X⟧ :=
  𝔣 10 ^ 2 * 𝔣 4 ^ 14 * invOfUnit (𝔣 2 ^ 12 * 𝔣 8 ^ 4) 1

private noncomputable def K : ℤ⟦X⟧ :=
  𝔣 10 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 ^ 4 * invOfUnit (𝔣 2 ^ 8) 1

private theorem K_equation : 𝔣 2 ^ 8 * K = 𝔣 10 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 ^ 4 := by
  have hc : constantCoeff (𝔣 2 ^ 8) = 1 := by simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]
  dsimp [K]
  rw [mul_comm (𝔣 2 ^ 8), mul_assoc, invOfUnit_mul _ _ hc, mul_one]

private theorem F_dissection : F = L + 4 * X * K := by
  have hL : (𝔣 2 ^ 12 * 𝔣 8 ^ 4) * L = 𝔣 10 ^ 2 * 𝔣 4 ^ 14 := by
    have hc : constantCoeff (𝔣 2 ^ 12 * 𝔣 8 ^ 4) = 1 := by
      simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
        constantCoeff_qEulerProduct (by decide : 1 ≤ 8)]
    dsimp [L]
    rw [mul_comm (𝔣 2 ^ 12 * 𝔣 8 ^ 4), mul_assoc, invOfUnit_mul _ _ hc, mul_one]
  have he : (𝔣 2 ^ 14 * 𝔣 8 ^ 4) * F =
      𝔣 2 ^ 2 * 𝔣 10 ^ 2 * (𝔣 4 ^ 14 + 4 * X * 𝔣 2 ^ 4 * 𝔣 4 ^ 2 * 𝔣 8 ^ 8) := by
    apply ((unit_euler 1 (by decide)).pow 4).mul_left_cancel
    linear_combination 𝔣 2 ^ 14 * 𝔣 8 ^ 4 * F_equation +
      𝔣 2 ^ 2 * 𝔣 10 ^ 2 * one_div_f1_pow_four_eight_twelve_two_dissection.1
  apply (((unit_euler 2 (by decide)).pow 14).mul
    ((unit_euler 8 (by decide)).pow 4)).mul_left_cancel
  linear_combination he - 𝔣 2 ^ 2 * hL - 4 * X * 𝔣 2 ^ 6 * 𝔣 8 ^ 4 * K_equation

private theorem L_even (n : ℕ) : coeff (2 * n + 1) L = 0 := by
  let B := 𝔣 1 ^ 12 * 𝔣 4 ^ 4
  have hc : constantCoeff B = 1 := by
    simp [B, constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 4)]
  have hb : expand 2 two_ne_zero B = 𝔣 2 ^ 12 * 𝔣 8 ^ 4 := by
    simp only [B, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 4 two_ne_zero (by decide), Nat.reduceMul]
  have hi := inverse_map B (expand 2 two_ne_zero).toRingHom hc (by
    change constantCoeff (expand 2 two_ne_zero B) = 1
    rw [hb]
    simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 8)])
  change expand 2 two_ne_zero (invOfUnit B 1) = invOfUnit (expand 2 two_ne_zero B) 1 at hi
  have hL : L = expand 2 two_ne_zero (𝔣 5 ^ 2 * 𝔣 2 ^ 14 * invOfUnit B 1) := by
    simp only [L, map_mul, map_pow, expand_qEulerProduct 2 5 two_ne_zero (by decide),
      expand_qEulerProduct 2 2 two_ne_zero two_ne_zero, Nat.reduceMul, hi, hb]
  rw [hL]
  exact coeff_expand_of_not_dvd _ _ _ (by omega)

private theorem K_mod_two_coeff (n : ℕ) : (2 : ℤ) ∣ coeff (4 * n + 2) K := by
  have hden : (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 2) ^ 8 =
      (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 16) := by
    simpa only [Nat.reducePow, Nat.reduceMul] using reduce_two_pow 2 3 (by decide) (by decide)
  have h10 : (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 10) ^ 2 =
      (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 20) := by
    simpa only [Nat.reducePow, Nat.reduceMul] using reduce_two_pow 10 1 (by decide) (by decide)
  have h4 : (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 4) ^ 2 =
      (PowerSeries.map (Int.castRingHom (ZMod 2))) (𝔣 8) := by
    simpa only [Nat.reducePow, Nat.reduceMul] using reduce_two_pow 4 1 (by decide) (by decide)
  let J := 𝔣 20 * 𝔣 8 ^ 5 * invOfUnit (𝔣 16) 1
  have hj : 𝔣 16 * J = 𝔣 20 * 𝔣 8 ^ 5 := by
    dsimp [J]
    rw [mul_comm (𝔣 16), mul_assoc, invOfUnit_mul _ _
      (constantCoeff_qEulerProduct (by decide : 1 ≤ 16)), mul_one]
  have hred : (PowerSeries.map (Int.castRingHom (ZMod 2))) K =
      (PowerSeries.map (Int.castRingHom (ZMod 2))) J := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) K_equation
    have h' := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hj
    simp only [map_mul, map_pow, hden, h10, h4] at h h'
    apply ((unit_euler 16 (by decide)).map
      (PowerSeries.map (Int.castRingHom (ZMod 2)))).mul_left_cancel
    linear_combination h - h'
  have hi := inverse_map (𝔣 4) (expand 4 (by decide)).toRingHom
    (constantCoeff_qEulerProduct (by decide : 1 ≤ 4)) (by
      change constantCoeff (expand 4 (by decide) (𝔣 4)) = 1
      rw [expand_qEulerProduct 4 4 (by decide) (by decide)]
      exact constantCoeff_qEulerProduct (by decide : 1 ≤ 16))
  change expand 4 (by decide) (invOfUnit (𝔣 4) 1) =
    invOfUnit (expand 4 (by decide) (𝔣 4)) 1 at hi
  have he : J = expand 4 (by decide) (𝔣 5 * 𝔣 2 ^ 5 * invOfUnit (𝔣 4) 1) := by
    simp only [J, map_mul, map_pow, expand_qEulerProduct 4 5 (by decide) (by decide),
      expand_qEulerProduct 4 2 (by decide) two_ne_zero, Nat.reduceMul, hi,
      expand_qEulerProduct 4 4 (by decide) (by decide)]
  have hz : coeff (4 * n + 2) ((PowerSeries.map (Int.castRingHom (ZMod 2))) K) = 0 := by
    rw [hred, he, map_expand]
    exact coeff_expand_of_not_dvd _ _ _ (by omega)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [coeff_map, Int.coe_castRingHom] using hz

private theorem F_mod_eight_coeff (n : ℕ) : (8 : ℤ) ∣ coeff (4 * n + 3) F := by
  have hL : coeff (4 * n + 3) L = 0 := by
    rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega]
    exact L_even (2 * n + 1)
  have he : coeff (4 * n + 3) F = 4 * coeff (4 * n + 2) K := by
    rw [F_dissection, map_add, hL, zero_add, mul_assoc, coeff_ofNat_mul,
      X_mul, coeff_succ_mul_X]
  obtain ⟨v, hv⟩ := K_mod_two_coeff n
  rw [he, hv]
  exact ⟨v, by ring⟩

/-- **Congruences modulo 16 and 8 for 5-regular cubic partitions with odd parts overlined.** Let
$a_5(n)$ be the number of $5$-regular cubic partitions of $n$ with odd parts overlined, that is,
the $n$th coefficient of $f_2 f_5^2 f_{20} / (f_1^2 f_4 f_{10})$, where
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Then for every $n \ge 0$, $16$ divides $a_5(8n + 7)$, and
$8$ divides $a_5(20n + 2j + 1)$ for each $j = 1, \ldots, 9$.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Corollary 3,
eqs. (76), (77) (`integers-2024-A101-cor-3`). -/
public theorem regularCubicOverlinedCount_five_mod_sixteen_eight (n : ℕ) :
    (16 : ℤ) ∣ regularCubicOverlinedCount 5 (8 * n + 7) ∧
      ∀ j ∈ Finset.Icc 1 9, (8 : ℤ) ∣ regularCubicOverlinedCount 5 (20 * n + 2 * j + 1)
    := by
  constructor
  · rw [show 8 * n + 7 = 2 * (4 * n + 3) + 1 by omega, odd_coeff]
    obtain ⟨v, hv⟩ := F_mod_eight_coeff n
    exact ⟨v, by rw [hv]; ring⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hm : ¬ 10 ∣ 10 * n + j := by omega
    rw [show 20 * n + 2 * j + 1 = 2 * (10 * n + j) + 1 by omega, odd_coeff]
    obtain ⟨v, hv⟩ := F_mod_four_coeff (10 * n + j) hm
    exact ⟨v, by rw [hv]; ring⟩

namespace regularCubicOverlinedCount_five_prime_mod_eight

-- Completing the square turns the exponents of the two factors of f₁ ψ into
-- (6z - 1)² and 3(2m + 1)². Keep the sign of the pentagonal term over ℤ.
private noncomputable def pent : ℤ⟦X⟧ := expand 24 (by decide) (𝔣 1) * X

private noncomputable def oddSquares : ℤ⟦X⟧ :=
  expand 8 (by decide) triangularThetaSeries * X

private noncomputable def tri : ℤ⟦X⟧ := expand 3 (by decide) oddSquares

private lemma pent_index (z : ℤ) : (6 * z - 1).natAbs ^ 2 = 24 * pentagonal z + 1 := by
  apply Int.natCast_inj.mp
  push_cast
  rw [sq_abs]
  linear_combination -12 * two_mul_natCast_pentagonal z

private lemma pent_at (z : ℤ) : coeff ((6 * z - 1).natAbs ^ 2) pent = z.negOnePow := by
  rw [pent_index, pent, coeff_succ_mul_X, coeff_expand_mul, qEulerProduct_one,
    coeff_pentagonalSeries_pentagonal]
  rfl

private lemma pent_support (n : ℕ) (hn : coeff n pent ≠ 0) :
    ∃ z : ℤ, n = (6 * z - 1).natAbs ^ 2 := by
  obtain _ | n := n
  · simp [pent] at hn
  rw [pent, coeff_succ_mul_X] at hn
  by_cases hd : 24 ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_expand_mul, qEulerProduct_one, ne_eq, coeff_pentagonalSeries_eq_zero_iff,
      not_not] at hn
    obtain ⟨z, rfl⟩ := hn
    exact ⟨z, (pent_index z).symm⟩
  · exact (hn (coeff_expand_of_not_dvd _ _ _ hd)).elim

private lemma odd_index (m : ℕ) : (2 * m + 1) ^ 2 = 8 * (m * (m + 1) / 2) + 1 := by
  have he : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have h := Nat.mul_div_cancel' he
  nlinarith

private lemma oddSquares_coeff (n : ℕ) :
    coeff n oddSquares = if Odd n ∧ IsSquare n then 1 else 0 := by
  classical
  by_cases h : Odd n ∧ IsSquare n
  · obtain ⟨a, rfl⟩ := h.2.exists_sq
    obtain ⟨m, rfl⟩ := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp h.1
    rw [ite_eq_left h, odd_index, oddSquares, coeff_succ_mul_X, coeff_expand_mul,
      coeff_triangularThetaSeries, ite_eq_left]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by
      have : 2 * m ≤ m * (m + 1) := by cases m <;> nlinarith
      omega), rfl⟩
  rw [ite_eq_right h]
  cases n with
  | zero => simp [oddSquares]
  | succ n =>
    rw [oddSquares, coeff_succ_mul_X]
    by_cases hd : 8 ∣ n
    · obtain ⟨k, rfl⟩ := hd
      rw [coeff_expand_mul, coeff_triangularThetaSeries, ite_eq_right]
      intro hk
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
      exact h ⟨⟨4 * (m * (m + 1) / 2), by omega⟩,
        ⟨2 * m + 1, by rw [← sq, odd_index]⟩⟩
    · exact coeff_expand_of_not_dvd _ _ _ hd

private lemma oddSquares_support (n : ℕ) (hn : coeff n oddSquares ≠ 0) :
    ∃ y : ℕ, n = y ^ 2 := by
  rw [oddSquares_coeff] at hn
  split_ifs at hn with h
  · exact h.2.exists_sq
  · contradiction

private lemma oddSquares_scale (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℕ) :
    coeff (p ^ 2 * a) oddSquares = coeff a oddSquares := by
  have hprime : p.Prime := Fact.out
  have hsq : IsSquare (p ^ 2 * a) ↔ IsSquare a := by
    constructor
    · rintro ⟨x, hx⟩
      have hd : p ∣ x * x := hx ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) a
      obtain ⟨y, rfl⟩ := (hprime.dvd_mul.mp hd).elim id id
      refine ⟨y, Nat.eq_of_mul_eq_mul_left (show 0 < p ^ 2 by positivity) ?_⟩
      linear_combination hx
    · rintro ⟨x, rfl⟩
      exact ⟨p * x, by ring⟩
  have ho := hprime.odd_of_ne_two (by omega)
  simp only [oddSquares_coeff, hsq, Nat.odd_mul, show Odd (p ^ 2) from ho.pow, true_and]

private lemma triple_scale (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (G : ℤ⟦X⟧) (b : ℤ)
    (hG : ∀ n, coeff (p ^ 2 * n) G = (b.negOnePow : ℤ) * coeff n G) (m : ℕ) :
    coeff (p ^ 2 * m) (expand 3 (by decide) G) =
      (b.negOnePow : ℤ) * coeff m (expand 3 (by decide) G) := by
  by_cases hd : 3 ∣ m
  · obtain ⟨a, rfl⟩ := hd
    rw [Nat.mul_left_comm, coeff_expand_mul, coeff_expand_mul, hG]
  · have h3 : ¬ 3 ∣ p := fun h => by have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 h; omega
    have hn : ¬ 3 ∣ p ^ 2 * m := fun h =>
      h3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_right hd))
    rw [coeff_expand_of_not_dvd _ _ _ hn, coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

private lemma pent_scale (p : ℕ) [Fact p.Prime] (s : ℤ) (hs : (6 * s + 1).natAbs = p)
    (n : ℕ) : coeff (p ^ 2 * n) pent = (s.negOnePow : ℤ) * coeff n pent := by
  by_cases h : ∃ z : ℤ, n = (6 * z - 1).natAbs ^ 2
  · obtain ⟨z, rfl⟩ := h
    have he : (6 * ((6 * s + 1) * z - s) - 1).natAbs ^ 2 =
        p ^ 2 * (6 * z - 1).natAbs ^ 2 := by
      rw [show 6 * ((6 * s + 1) * z - s) - 1 = (6 * s + 1) * (6 * z - 1) by ring,
        Int.natAbs_mul, hs, mul_pow]
    have hsign : ((6 * s + 1) * z).negOnePow = z.negOnePow :=
      (Int.negOnePow_eq_iff _ _).mpr ⟨3 * s * z, by ring⟩
    rw [← he, pent_at, pent_at, Int.negOnePow_sub, hsign, mul_comm]
    rfl
  have hn : coeff n pent = 0 := by_contra fun hn => h (pent_support n hn)
  rw [hn, mul_zero]
  by_contra hc
  obtain ⟨z, hz⟩ := pent_support _ hc
  have hd : p ∣ (6 * z - 1).natAbs := (Fact.out : p.Prime).dvd_of_dvd_pow
    (hz ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) n :
      p ∣ (6 * z - 1).natAbs ^ 2)
  have hi : (6 * s + 1) ∣ (6 * z - 1) := by
    rw [← Int.natAbs_dvd_natAbs, hs]
    exact hd
  obtain ⟨u, hu⟩ := hi
  apply h
  refine ⟨z - s * u, Nat.eq_of_mul_eq_mul_left
    (pow_pos (Fact.out : p.Prime).pos 2) ?_⟩
  have he : 6 * (z - s * u) - 1 = u := by linarith
  rw [hz, he, hu, Int.natAbs_mul, hs, mul_pow]

private lemma norm_index (n : ℕ) : coeff (24 * n + 4) (pent * tri) = coeff n (𝔣 2 ^ 2) := by
  have h : 𝔣 1 * triangularThetaSeries = 𝔣 2 ^ 2 := by
    rw [mul_comm, qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
    exact triangularThetaSeries_mul_pentagonal
  have he : pent * tri = expand 24 (by decide) (𝔣 2 ^ 2) * X ^ 4 := by
    rw [← h, pent, tri, oddSquares, map_mul, expand_X, ← expand_mul, map_mul]
    norm_num
    ring
  rw [he, coeff_mul_X_pow, coeff_expand_mul]

private lemma norm_divisibility (p : ℕ) [Fact p.Prime] (hleg : legendreSym p (-3) = -1)
    (x y : ℕ) (hd : p ∣ x ^ 2 + 3 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    apply (legendreSym.eq_neg_one_iff p).mp hleg
    refine ⟨(x : ZMod p) / y, ?_⟩
    push_cast
    field_simp
    linear_combination -hz
  rw [hy] at hz
  have hx : (x : ZMod p) = 0 := by simpa using hz
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hx, (ZMod.natCast_eq_zero_iff _ _).mp hy⟩

-- Only terms whose two exponents are divisible by p² can occur at a multiple of p.
private lemma pent_mul_descend (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (s : ℤ) (hs : (6 * s + 1).natAbs = p)
    (G : ℤ⟦X⟧) (r : ℤ) (hsupp : ∀ n, coeff n G ≠ 0 → ∃ y : ℕ, n = y ^ 2)
    (hscale : ∀ n, coeff (p ^ 2 * n) G = (r.negOnePow : ℤ) * coeff n G)
    (k : ℕ) (hk : p ∣ k) :
    coeff k (pent * expand 3 (by decide) G) = ((s + r).negOnePow : ℤ) *
      coeff k (expand (p ^ 2) (by positivity) (pent * expand 3 (by decide) G)) := by
  rw [map_mul (expand (p ^ 2) _) pent _, coeff_mul, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hsum : i + j = k := Finset.mem_antidiagonal.mp hij
  by_cases h : p ^ 2 ∣ i ∧ p ^ 2 ∣ j
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, pent_scale p s hs, triple_scale p hp G r hscale,
      Int.negOnePow_add, Units.val_mul]
    ring
  have hz : coeff i pent * coeff j (expand 3 (by decide) G) = 0 := by
    by_contra hn
    obtain ⟨z, rfl⟩ := pent_support i (left_ne_zero_of_mul hn)
    have hj := right_ne_zero_of_mul hn
    obtain ⟨m, rfl⟩ : 3 ∣ j := by_contra fun hd => hj (coeff_expand_of_not_dvd _ _ _ hd)
    rw [coeff_expand_mul] at hj
    obtain ⟨y, rfl⟩ := hsupp m hj
    obtain ⟨hx, hy⟩ := norm_divisibility p hleg (6 * z - 1).natAbs y (hsum ▸ hk)
    exact h ⟨pow_dvd_pow_of_dvd hx 2, dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) _⟩
  rw [hz]
  by_cases hi : p ^ 2 ∣ i
  · rw [coeff_expand_of_not_dvd _ _ _ (show ¬ p ^ 2 ∣ j from fun hj => h ⟨hi, hj⟩),
      mul_zero, mul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul, mul_zero]

private lemma descend (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1)
    (s : ℤ) (hs : (6 * s + 1).natAbs = p) (k : ℕ) (hk : p ∣ k) :
    coeff k (pent * tri) = (s.negOnePow : ℤ) *
      coeff k (expand (p ^ 2) (by positivity) (pent * tri)) := by
  simpa only [add_zero, tri] using pent_mul_descend p hp hleg s hs oddSquares 0
    oddSquares_support (by simpa using oddSquares_scale p hp) k hk

private lemma iterate_descent (p : ℕ) (hp : 0 < p) (S : ℤ⟦X⟧) (s : ℤ)
    (step : ∀ k, p ∣ k → coeff k S = (s.negOnePow : ℤ) *
      coeff k (expand (p ^ 2) (by positivity) S)) (δ m : ℕ) :
    coeff (p ^ (2 * δ) * m) S = (-1 : ℤ) ^ ((δ : ℤ) * s).natAbs * coeff m S := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [show p ^ (2 * (δ + 1)) * m = p ^ 2 * (p ^ (2 * δ) * m) by
      rw [Nat.mul_succ, pow_add]; ring]
    rw [step _ (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _),
      coeff_expand_mul, ih, ← Int.coe_negOnePow ℤ, ← Int.coe_negOnePow ℤ,
      Nat.cast_succ, add_mul, one_mul, Int.negOnePow_add, Units.val_mul]
    simp only [Int.cast_id]
    ring

private lemma sign_index (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s : ℤ)
    (hs : s = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    (6 * s + 1).natAbs = p ∧ p ^ 2 ≡ 1 [MOD 6] := by
  have hprime : p.Prime := Fact.out
  have h2 : ¬ 2 ∣ p := fun h => by have := hprime.eq_one_or_self_of_dvd 2 h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := hprime.eq_one_or_self_of_dvd 3 h; omega
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
  constructor
  · split at hs <;> omega
  · change p ^ 2 % 6 = 1
    rw [Nat.pow_mod]
    rcases hr with hr | hr <;> rw [hr]

private lemma level_five_base (n : ℕ) :
    regularCubicOverlinedCount 5 (10 * n + 1) ≡ 2 * coeff n (𝔣 2 ^ 2) [ZMOD 8] := by
  have hc := congrArg (coeff (5 * n)) F_mod_four
  simp only [coeff_map, Int.coe_castRingHom] at hc
  have he : 𝔣 10 ^ 2 = expand 5 (by decide) (𝔣 2 ^ 2) := by
    rw [map_pow, expand_qEulerProduct 5 2 (by decide) (by decide)]
  rw [he, coeff_expand_mul] at hc
  have hm := (ZMod.intCast_eq_intCast_iff _ _ 4).mp hc
  rw [show 10 * n + 1 = 2 * (5 * n) + 1 by ring, odd_coeff]
  unfold Int.ModEq at *
  omega

private lemma progression (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1)
    (s : ℤ) (hs : (6 * s + 1).natAbs = p) (hp6 : p ^ 2 ≡ 1 [MOD 6]) (δ n : ℕ) :
    regularCubicOverlinedCount 5 (10 * p ^ (2 * δ) * n + (5 * p ^ (2 * δ) - 2) / 3) ≡
      2 * (-1) ^ ((δ : ℤ) * s).natAbs * coeff n (𝔣 2 ^ 2) [ZMOD 8] := by
  let P := p ^ (2 * δ)
  have hP : P % 6 = 1 := by
    have h : P ≡ 1 [MOD 6] := by simpa only [P, pow_mul, one_pow] using hp6.pow δ
    exact h
  let m := P * n + P / 6
  have hi : 10 * P * n + (5 * P - 2) / 3 = 10 * m + 1 := by
    dsimp only [m]
    rw [mul_assoc]
    omega
  have hm : 24 * m + 4 = P * (24 * n + 4) := by
    dsimp only [m]
    rw [mul_add P, mul_left_comm P 24, mul_comm P 4]
    omega
  rw [hi, mul_assoc, ← norm_index n,
    ← iterate_descent p (by omega) _ s (descend p hp hleg s hs) δ (24 * n + 4),
    ← hm, norm_index]
  exact level_five_base m

private lemma norm_not_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n t : ℕ) (ht : ¬ p ∣ t) :
    ¬ p ^ 2 ∣ p * (p * (24 * n + 4) + 24 * t) := by
  rw [pow_two, Nat.mul_dvd_mul_iff_left (by omega : 0 < p)]
  have hprime : p.Prime := Fact.out
  have h24 : ¬ p ∣ 24 := by
    intro hd
    have hx : p ∣ 3 * 2 ^ 3 := hd
    rcases hprime.dvd_mul.mp hx with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hprime.dvd_of_dvd_pow h)
      omega
  intro hu
  have h := (Nat.dvd_add_right (dvd_mul_right p (24 * n + 4))).mp hu
  exact ht ((hprime.dvd_mul.mp h).resolve_left h24)

-- The exclusion is p ∤ t, not a bound on t. This also treats the fourth progression
-- by substituting 4t for t and 4n + 2 for n.
private lemma vanishing (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1)
    (s : ℤ) (hs : (6 * s + 1).natAbs = p) (hp6 : p ^ 2 ≡ 1 [MOD 6]) (δ n t : ℕ)
    (ht : ¬ p ∣ t) :
    regularCubicOverlinedCount 5 (10 * p ^ (2 * δ + 2) * n + 10 * p ^ (2 * δ + 1) * t +
      (5 * p ^ (2 * δ + 2) - 2) / 3) ≡ 0 [ZMOD 8] := by
  let m := p ^ 2 * n + p * t + p ^ 2 / 6
  let u := p * (24 * n + 4) + 24 * t
  have hr : p ^ 2 % 6 = 1 := hp6
  have hi : 24 * m + 4 = p * u := by
    have h : p * u = 24 * (p ^ 2 * n + p * t) + 4 * p ^ 2 := by dsimp [u]; ring
    rw [h]
    dsimp only [m]
    omega
  have hd : ¬ p ^ 2 ∣ p * u := norm_not_dvd p hp n t ht
  have hz : coeff m (𝔣 2 ^ 2) = 0 := by
    rw [← norm_index, hi, descend p hp hleg s hs _ (dvd_mul_right p u),
      coeff_expand_of_not_dvd _ _ _ hd, mul_zero]
  have he : 10 * p ^ (2 * δ + 2) * n + 10 * p ^ (2 * δ + 1) * t +
      (5 * p ^ (2 * δ + 2) - 2) / 3 = 10 * p ^ (2 * δ) * m + (5 * p ^ (2 * δ) - 2) / 3 := by
    let P := p ^ (2 * δ)
    have hP : 0 < P := by dsimp [P]; positivity
    have h : 5 * p ^ (2 * δ + 2) = 30 * P * (p ^ 2 / 6) + 5 * P := by
      rw [pow_add]
      conv_lhs => rw [show p ^ 2 = 6 * (p ^ 2 / 6) + 1 by omega]
      dsimp [P]
      ring
    have h' : 10 * p ^ (2 * δ) * m = 10 * p ^ (2 * δ + 2) * n +
        10 * p ^ (2 * δ + 1) * t + 10 * P * (p ^ 2 / 6) := by
      dsimp [m, P]
      rw [pow_add, pow_add]
      ring
    rw [h', h, show 30 * P * (p ^ 2 / 6) = 3 * (10 * P * (p ^ 2 / 6)) by ring]
    change _ = _ + (5 * P - 2) / 3
    omega
  rw [he]
  exact (progression p hp hleg s hs hp6 δ m).trans (by rw [hz, mul_zero])

private noncomputable def signedSquares : ℤ⟦X⟧ :=
  positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)

private lemma twist_squares :
    signedSquares - rescale (-1 : ℤ) signedSquares = -(2 * oddSquares) := by
  ext n
  rw [map_sub, coeff_rescale, map_neg, coeff_ofNat_mul, oddSquares_coeff]
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn.neg_one_pow, Nat.not_odd_iff_even.mpr hn]
  by_cases hs : IsSquare n
  · obtain ⟨a, rfl⟩ := hs.exists_sq
    have ha := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp hn
    have hpos : 0 < a := by obtain ⟨m, hm⟩ := ha; omega
    rw [signedSquares, coeff_positiveUnilateralSeries, Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, ha.neg_one_pow, hn.neg_one_pow, ite_eq_left ⟨hn, hs⟩]
      norm_num
    · intro b _ hb
      exact ite_eq_right fun he => hb (by nlinarith only [he])
    · exact fun h => (h (Finset.mem_Icc.mpr ⟨hpos, by nlinarith⟩)).elim
  have hz : coeff n signedSquares = 0 := by
    rw [signedSquares, coeff_positiveUnilateralSeries]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun he => hs ⟨a, by rw [← he, sq]⟩
  simp [hz, hs]

-- The odd squares have exponents 8T + 1, where T runs over triangular numbers.
private lemma odd_euler_square (n : ℕ) :
    2 * coeff (4 * n + 2) (𝔣 2 ^ 2) =
      -(4 * coeff n (𝔣 1 * expand 4 (by decide) triangularThetaSeries)) := by
  have he : 𝔣 1 ^ 2 = 𝔣 2 * (1 + 2 * signedSquares) := by
    rw [qEulerProduct_square_theta_identity.1, qEulerProduct_square_theta_identity.2]
    rfl
  have hf : 𝔣 2 = expand 2 (by decide) (𝔣 1) := by
    rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
  have ht : 𝔣 1 ^ 2 - rescale (-1 : ℤ) (𝔣 1 ^ 2) =
      -(4 * (expand 2 (by decide) (𝔣 1 * expand 4 (by decide) triangularThetaSeries) * X)) := by
    rw [he, map_mul, map_add, map_one, map_mul, map_ofNat,
      show rescale (-1 : ℤ) (𝔣 2) = 𝔣 2 from twist_even 1 one_ne_zero,
      map_mul, ← expand_mul, ← hf]
    have h := twist_squares
    rw [oddSquares] at h
    linear_combination 2 * 𝔣 2 * h
  have hc := congrArg (coeff (2 * n + 1)) ht
  have hn : Odd (2 * n + 1) := ⟨n, rfl⟩
  simp only [map_sub, coeff_rescale, hn.neg_one_pow, map_neg, coeff_ofNat_mul,
    coeff_succ_mul_X, coeff_expand_mul] at hc
  rw [hf, ← map_pow, show 4 * n + 2 = 2 * (2 * n + 1) by ring, coeff_expand_mul]
  linarith

private lemma subprogression (P n : ℕ) (hP : 0 < P) :
    40 * P * n + (65 * P - 2) / 3 = 10 * P * (4 * n + 2) + (5 * P - 2) / 3 := by
  rw [show 10 * P * (4 * n + 2) = 40 * P * n + 20 * P by ring]
  omega

private lemma progression_four (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-3) = -1) (s : ℤ) (hs : (6 * s + 1).natAbs = p)
    (hp6 : p ^ 2 ≡ 1 [MOD 6]) (δ n : ℕ) :
    coeff n (𝔣 4 * PowerSeries.mk fun m =>
      regularCubicOverlinedCount 5 (40 * p ^ (2 * δ) * m + (65 * p ^ (2 * δ) - 2) / 3)) ≡
        4 * (-1) ^ ((δ : ℤ) * s).natAbs * coeff n (𝔣 1 * 𝔣 8 ^ 2) [ZMOD 8] := by
  let A := PowerSeries.mk fun m =>
    regularCubicOverlinedCount 5 (40 * p ^ (2 * δ) * m + (65 * p ^ (2 * δ) - 2) / 3)
  let B := 𝔣 1 * expand 4 (by decide) triangularThetaSeries
  let c := (-1 : ℤ) ^ ((δ : ℤ) * s).natAbs
  have he : 𝔣 4 * B = 𝔣 1 * 𝔣 8 ^ 2 := by
    have h : 𝔣 1 * triangularThetaSeries = 𝔣 2 ^ 2 := by
      rw [mul_comm, qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
      exact triangularThetaSeries_mul_pentagonal
    have h' := congrArg (expand 4 (by decide)) h
    rw [map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 2 (by decide) (by decide)] at h'
    change 𝔣 4 * expand 4 _ triangularThetaSeries = 𝔣 8 ^ 2 at h'
    rw [← h']
    exact mul_left_comm _ _ _
  have hc (m : ℕ) : coeff m A ≡ 4 * c * coeff m B [ZMOD 8] := by
    rw [show coeff m A = _ from coeff_mk m _, subprogression _ _ (by positivity)]
    apply (progression p hp hleg s hs hp6 δ (4 * m + 2)).trans
    have h : 2 * coeff (4 * m + 2) (𝔣 2 ^ 2) = -(4 * coeff m B) := odd_euler_square m
    change 2 * c * _ ≡ _ [ZMOD 8]
    rw [show 2 * c * coeff (4 * m + 2) (𝔣 2 ^ 2) = -(4 * c * coeff m B) by
      linear_combination c * h]
    rw [Int.modEq_iff_dvd]
    exact ⟨c * coeff m B, by ring⟩
  change coeff n (𝔣 4 * A) ≡ 4 * c * coeff n (𝔣 1 * 𝔣 8 ^ 2) [ZMOD 8]
  rw [← he, coeff_mul, coeff_mul, Finset.mul_sum]
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← Int.modEq_iff_dvd, mul_left_comm (4 * c)]
  exact (hc i.2).mul_left _

end regularCubicOverlinedCount_five_prime_mod_eight

/-- **Congruences modulo 8 for 5-regular cubic partitions with odd parts overlined.** Write
$f_k = \prod_{m \ge 1} (1 - q^{km})$ for the Euler products in the ring of integer power series
in $q$, and $a_5(n)$ for the $n$th coefficient of $f_2 f_5^2 f_{20} / (f_1^2 f_4 f_{10})$, the
number of $5$-regular cubic partitions of $n$ with odd parts overlined. Let $p \ge 5$ be a prime
with Legendre symbol $\left(\frac{-3}{p}\right) = -1$, let $s = (p - 1)/6$ if $p \equiv 1 \pmod 6$
and $s = (-p - 1)/6$ otherwise, and let $\delta \ge 0$. Then, comparing coefficients of power
series in $q$,
$$
\sum_{n \ge 0} a_5\left(10p^{2\delta} n + \frac{5p^{2\delta} - 2}{3}\right) q^n \equiv
2 (-1)^{\delta s} f_2^2 \pmod{8},
$$
$$
f_4 \sum_{n \ge 0} a_5\left(40p^{2\delta} n + \frac{65p^{2\delta} - 2}{3}\right) q^n \equiv
4 (-1)^{\delta s} f_1 f_8^2 \pmod{8},
$$
and for all $n \ge 0$ and $1 \le t \le p - 1$,
$$
a_5\left(10p^{2\delta+2} n + 10p^{2\delta+1} t + \frac{5p^{2\delta+2} - 2}{3}\right) \equiv 0
\pmod{8},
$$
$$
a_5\left(40p^{2\delta+2} n + 40p^{2\delta+1} t + \frac{65p^{2\delta+2} - 2}{3}\right) \equiv 0
\pmod{8}.
$$

The divisions by $3$ are exact. With $\psi(q) = f_2^2 / f_1$ and $\psi(q^4) = f_8^2 / f_4$, the
power series congruences are the paper's $\sum_n a_5(\ldots) q^n \equiv 2 (-1)^{\delta s} f_1
\psi(q) \pmod{8}$ and $\sum_n a_5(\ldots) q^n \equiv 4 (-1)^{\delta s} f_1 \psi(q^4) \pmod{8}$,
the second multiplied by $f_4$.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 9,
eqs. (64)–(67) (`integers-2024-A101-thm-9`). -/
public theorem regularCubicOverlinedCount_five_prime_mod_eight (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1)
    (s : ℤ) (hs : s = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) (δ : ℕ) :
    (∀ n : ℕ, regularCubicOverlinedCount 5 (10 * p ^ (2 * δ) * n + (5 * p ^ (2 * δ) - 2) / 3) ≡
        2 * (-1) ^ ((δ : ℤ) * s).natAbs * coeff n (𝔣 2 ^ 2) [ZMOD 8]) ∧
      (∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 5 (10 * p ^ (2 * δ + 2) * n + 10 * p ^ (2 * δ + 1) * t +
          (5 * p ^ (2 * δ + 2) - 2) / 3) ≡ 0 [ZMOD 8]) ∧
      (∀ n : ℕ, coeff n (𝔣 4 * PowerSeries.mk fun m =>
          regularCubicOverlinedCount 5 (40 * p ^ (2 * δ) * m + (65 * p ^ (2 * δ) - 2) / 3)) ≡
        4 * (-1) ^ ((δ : ℤ) * s).natAbs * coeff n (𝔣 1 * 𝔣 8 ^ 2) [ZMOD 8]) ∧
      ∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 5 (40 * p ^ (2 * δ + 2) * n + 40 * p ^ (2 * δ + 1) * t +
          (65 * p ^ (2 * δ + 2) - 2) / 3) ≡ 0 [ZMOD 8] := by
  obtain ⟨hs', hp6⟩ := regularCubicOverlinedCount_five_prime_mod_eight.sign_index p hp s hs
  have hn (t : ℕ) (ht : 1 ≤ t) (htp : t ≤ p - 1) : ¬ p ∣ t := by
    intro h
    have := Nat.le_of_dvd ht h
    omega
  refine ⟨regularCubicOverlinedCount_five_prime_mod_eight.progression p hp hleg s hs' hp6 δ,
    fun n t ht htp => regularCubicOverlinedCount_five_prime_mod_eight.vanishing
      p hp hleg s hs' hp6 δ n t (hn t ht htp),
    regularCubicOverlinedCount_five_prime_mod_eight.progression_four p hp hleg s hs' hp6 δ, ?_⟩
  intro n t ht htp
  have h4 : ¬ p ∣ 4 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
  have hnt : ¬ p ∣ 4 * t := fun h =>
    hn t ht htp (((Fact.out : p.Prime).dvd_mul.mp h).resolve_left h4)
  rw [add_right_comm, regularCubicOverlinedCount_five_prime_mod_eight.subprogression _ _
    (by positivity), add_right_comm, show 40 * p ^ (2 * δ + 1) * t =
      10 * p ^ (2 * δ + 1) * (4 * t) by ring]
  exact regularCubicOverlinedCount_five_prime_mod_eight.vanishing p hp hleg s hs' hp6 δ
    (4 * n + 2) (4 * t) hnt

open regularCubicOverlinedCount_five_prime_mod_eight in
/-- **Congruences modulo 6 for 3-regular cubic partitions with odd parts overlined.** Let
$a_3(n)$ be the number of $3$-regular cubic partitions of $n$ with odd parts overlined, and let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Let $p \ge 5$ be a prime with Legendre symbol
$\left(\frac{-3}{p}\right) = -1$, and let $\delta \ge 0$. Then for every $n \ge 0$,
$$a_3\left(8p^{2\delta} n + \frac{4p^{2\delta} - 1}{3}\right) \equiv 2c_n \pmod 6,$$
where $c_n$ is the coefficient of $q^n$ in $f_1 f_3$, and for all $n \ge 0$ and all $t$ with
$1 \le t \le p - 1$,
$$a_3\left(8p^{2\delta+2} n + 8p^{2\delta+1} t + \frac{4p^{2\delta+2} - 1}{3}\right)
\equiv 0 \pmod 6.$$
The divisions by $3$ are exact.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 7, eq. (46)
and the unnumbered congruence after it (`integers-2024-A101-thm-7`). -/
public theorem regularCubicOverlinedCount_three_prime_mod_six (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hleg : legendreSym p (-3) = -1) (δ : ℕ) :
    (∀ n : ℕ, regularCubicOverlinedCount 3 (8 * p ^ (2 * δ) * n + (4 * p ^ (2 * δ) - 1) / 3) ≡
        2 * coeff n (𝔣 1 * 𝔣 3) [ZMOD 6]) ∧
      ∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 3 (8 * p ^ (2 * δ + 2) * n + 8 * p ^ (2 * δ + 1) * t +
          (4 * p ^ (2 * δ + 2) - 1) / 3) ≡ 0 [ZMOD 6] := by
  let s := if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6
  obtain ⟨hs, hp6⟩ := sign_index p hp s rfl
  have hpow (d : ℕ) : p ^ (2 * d) % 6 = 1 := by
    have h : p ^ (2 * d) ≡ 1 [MOD 6] := by simpa [pow_mul] using hp6.pow d
    exact h
  let S := pent * expand 3 (by decide) pent
  have hindex (n : ℕ) : coeff (24 * n + 4) S = coeff n (𝔣 1 * 𝔣 3) := by
    have he : S = expand 24 (by decide) (𝔣 1 * 𝔣 3) * X ^ 4 := by
      have h3 : 𝔣 3 = expand 3 (by decide) (𝔣 1) :=
        (expand_qEulerProduct 3 1 (by decide) (by decide)).symm
      dsimp only [S, pent]
      rw [h3, map_mul, expand_X, map_mul, ← expand_mul, ← expand_mul]
      norm_num
      ring
    rw [he, coeff_mul_X_pow, coeff_expand_mul]
  -- Both factors acquire the same sign at a prime-square step.
  have step (k : ℕ) (hk : p ∣ k) : coeff k S =
      coeff k (expand (p ^ 2) (by positivity) S) := by
    have hsup (n : ℕ) (hn : coeff n pent ≠ 0) : ∃ y : ℕ, n = y ^ 2 := by
      obtain ⟨z, hz⟩ := pent_support n hn
      exact ⟨_, hz⟩
    simpa [S] using pent_mul_descend p hp hleg s hs pent (-s) hsup
      (by rw [Int.negOnePow_neg]; exact pent_scale p s hs) k hk
  have hiter (k : ℕ) : coeff (p ^ (2 * δ) * k) S = coeff k S := by
    simpa using iterate_descent p (by omega) S 0 (by simpa using step) δ k
  -- If P = 6b + 1 then the count index is 8(A + b) + 1.
  have hbase (P A : ℕ) (hP : P % 6 = 1) :
      regularCubicOverlinedCount 3 (8 * A + (4 * P - 1) / 3) ≡
        2 * coeff (24 * A + 4 * P) S [ZMOD 6] := by
    rw [show 8 * A + (4 * P - 1) / 3 = 8 * (A + P / 6) + 1 by omega,
      show 24 * A + 4 * P = 24 * (A + P / 6) + 4 by omega, hindex]
    exact regularCubicOverlinedCount_three_eight_mul_add_one _
  constructor
  · intro n
    rw [mul_assoc]
    apply (hbase _ _ (hpow δ)).trans
    rw [show 24 * (p ^ (2 * δ) * n) + 4 * p ^ (2 * δ) = p ^ (2 * δ) * (24 * n + 4) by
      ring, hiter, hindex]
  · intro n t ht hlt
    have hnt : ¬ p ∣ t := fun h => by have := Nat.le_of_dvd ht h; omega
    have hQ : p ^ (2 * δ + 2) % 6 = 1 := by rw [← Nat.mul_succ]; exact hpow _
    rw [mul_assoc, mul_assoc 8 (p ^ (2 * δ + 1)), ← mul_add]
    apply (hbase _ _ hQ).trans
    have he : 24 * (p ^ (2 * δ + 2) * n + p ^ (2 * δ + 1) * t) + 4 * p ^ (2 * δ + 2) =
        p ^ (2 * δ) * (p * (p * (24 * n + 4) + 24 * t)) := by
      rw [pow_add, pow_add]
      ring
    rw [he, hiter, step _ (dvd_mul_right _ _),
      coeff_expand_of_not_dvd _ _ _ (norm_not_dvd p hp n t hnt), mul_zero]

end

end MetaMathlibExt
