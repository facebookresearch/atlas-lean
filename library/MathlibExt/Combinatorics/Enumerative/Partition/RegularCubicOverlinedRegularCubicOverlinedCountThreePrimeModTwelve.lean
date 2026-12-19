/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruences modulo twelve for three-regular cubic partitions

The base congruence follows from the two-dissection of `f₁ f₃` modulo four and
Gauss's square-theta product modulo three. Euler's pentagonal number theorem identifies
the parity of the coefficient with the number of representations of `24n + 10` as
`4x² + 6y²` by positive `x` and `y` coprime to 6. At a prime with
`legendreSym p (-6) = -1`, divisibility of a represented value forces both coordinates
to be divisible by the prime, giving the prime-power congruence and vanishing progressions.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 6,
eqs. (26), (27) (`integers-2024-A101-thm-6`).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private abbrev reduce3 := map (Int.castRingHom (ZMod 3))

private noncomputable def squareTheta : ℤ⟦X⟧ :=
  rescale (-1) (mk fun n ↦ (Nat.card {x : ℤ // x.natAbs ^ 2 = n} : ℤ))

private lemma squareTheta_support (n : ℕ) (hn : coeff n squareTheta ≠ 0) :
    n % 4 = 0 ∨ n % 4 = 1 := by
  have he : Nonempty {x : ℤ // x.natAbs ^ 2 = n} := by
    by_contra h
    have : IsEmpty {x : ℤ // x.natAbs ^ 2 = n} := not_nonempty_iff.mp h
    simp [squareTheta, coeff_rescale] at hn
  obtain ⟨⟨x, hx⟩⟩ := he
  rw [← hx, Nat.pow_mod]
  have hm := Nat.mod_lt x.natAbs (by decide : 0 < 4)
  generalize x.natAbs % 4 = r at *
  interval_cases r <;> norm_num

private lemma squareTheta_sq_support (n : ℕ) (hn : n % 4 = 3) :
    coeff n (squareTheta ^ 2) = 0 := by
  rw [pow_two, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  by_cases hi : coeff i squareTheta = 0
  · simp [hi]
  by_cases hj : coeff j squareTheta = 0
  · simp [hj]
  have hs := Finset.mem_antidiagonal.mp hij
  have hi' := squareTheta_support i hi
  have hj' := squareTheta_support j hj
  have hr : (i % 4 + j % 4) % 4 = 3 := by rw [← Nat.add_mod, hs, hn]
  omega

private lemma squareTheta_product_support (n : ℕ) (hn : n % 4 = 3) :
    coeff n (squareTheta ^ 2 * 𝔣 4 ^ 2) = 0 := by
  have he : 𝔣 4 ^ 2 = expand 4 (by decide) (𝔣 1 ^ 2) := by
    rw [map_pow, qEulerProduct_eq_expand 4 (by decide), qEulerProduct_one]
  rw [he, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  by_cases hj : 4 ∣ j
  · have hs := Finset.mem_antidiagonal.mp hij
    have hi : i % 4 = 3 := by
      have hj' := Nat.mod_eq_zero_of_dvd hj
      have hm : (i % 4 + j % 4) % 4 = 3 := by rw [← Nat.add_mod, hs, hn]
      have hl := Nat.mod_lt i (by decide : 0 < 4)
      omega
    rw [squareTheta_sq_support i hi, zero_mul]
  · rw [coeff_expand_of_not_dvd 4 (by decide) _ hj, mul_zero]

private lemma euler_nonzero_mod_three (k : ℕ) (hk : 1 ≤ k) : reduce3 (𝔣 k) ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  rw [← coeff_zero_eq_constantCoeff] at hc
  simp only [reduce3, coeff_map, coeff_zero_eq_constantCoeff, constantCoeff_zero,
    constantCoeff_qEulerProduct hk, map_one] at hc
  exact one_ne_zero hc

private lemma count_mod_three (n : ℕ) (hn : n % 4 = 3) :
    regularCubicOverlinedCount 3 n ≡ 0 [ZMOD 3] := by
  have hpow (k : ℕ) (hk : 0 < k) : reduce3 (𝔣 (3 * k)) = reduce3 (𝔣 k) ^ 3 := by
    rw [← map_pow]
    ext j
    simp only [reduce3, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
    simpa [Nat.mul_comm] using (qEulerProduct_iterated_primePower_congruence 3 1 k 1 1
      Nat.prime_three hk (by decide) (by decide) (by decide) j).symm
  have h3 := hpow 1 (by decide)
  have h6 := hpow 2 (by decide)
  have h12 := hpow 4 (by decide)
  norm_num1 at h3 h6 h12
  have hg := congrArg reduce3 (regularCubicOverlinedCount_generatingFunction (l := 3) (by decide))
  have hm : mk (regularCubicOverlinedCount 3) = regularCubicOverlinedSeries 3 := by
    ext j
    simp [regularCubicOverlinedCount]
  rw [hm] at hg
  simp only [map_mul, map_pow] at hg
  norm_num1 at hg
  rw [h3, h6, h12] at hg
  have hA : reduce3 (𝔣 2) ^ 2 * reduce3 (regularCubicOverlinedSeries 3) =
      reduce3 (𝔣 1) ^ 4 * reduce3 (𝔣 4) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (euler_nonzero_mod_three 1 (by decide)))
      (euler_nonzero_mod_three 4 (by decide))) (euler_nonzero_mod_three 2 (by decide)))
    linear_combination hg
  have ht : squareTheta * 𝔣 2 = 𝔣 1 ^ 2 := by
    simpa [squareTheta, qEulerProduct_one, qEulerProduct_eq_expand 2 (by decide)] using
      phiFiveCoreAnalog_five_pow_mul.theta_euler_product
        (mk fun j ↦ (Nat.card {x : ℤ // x.natAbs ^ 2 = j} : ℤ)) (fun _ ↦ coeff_mk _ _)
  have he : reduce3 (regularCubicOverlinedSeries 3) =
      reduce3 (squareTheta ^ 2 * 𝔣 4 ^ 2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (euler_nonzero_mod_three 2 (by decide)))
    have ht3 := congrArg reduce3 ht
    simp only [map_mul, map_pow] at ht3
    rw [hA, map_mul, map_pow, map_pow]
    linear_combination -reduce3 (𝔣 4) ^ 2 * congrArg (fun x ↦ x ^ 2) ht3
  have hc := congrArg (coeff n) he
  simp only [reduce3, coeff_map, Int.coe_castRingHom,
    squareTheta_product_support n hn, Int.cast_zero] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 3).mp hc

private abbrev red4 := map (Int.castRingHom (ZMod 4))

private abbrev red2 := map (Int.castRingHom (ZMod 2))

private noncomputable def dissectionDenom : ℤ⟦X⟧ :=
  𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2

private noncomputable def dissectionInverse : ℤ⟦X⟧ := invOfUnit dissectionDenom 1

private noncomputable def dissectionEven : ℤ⟦X⟧ :=
  𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6 * dissectionInverse

private noncomputable def dissectionOdd : ℤ⟦X⟧ :=
  𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4 * dissectionInverse

private lemma dissection_inverse_mul : dissectionDenom * dissectionInverse = 1 := by
  apply mul_invOfUnit
  simp (disch := decide) [dissectionDenom, constantCoeff_qEulerProduct]

private lemma dissection_even_mul : dissectionDenom * dissectionEven =
    𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6 := by
  dsimp only [dissectionEven]
  linear_combination (𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6) * dissection_inverse_mul

private lemma dissection_odd_mul : dissectionDenom * dissectionOdd =
    𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4 := by
  dsimp only [dissectionOdd]
  linear_combination (𝔣 2 ^ 6 * 𝔣 3 ^ 2 * 𝔣 12 ^ 4) * dissection_inverse_mul

private lemma dissection_unit : IsUnit dissectionDenom := by
  rw [isUnit_iff_constantCoeff]
  simp (disch := decide) [dissectionDenom, constantCoeff_qEulerProduct]

private lemma dissection : 𝔣 1 * 𝔣 3 =
    expand 2 (by decide) dissectionEven - X * expand 2 (by decide) dissectionOdd := by
  have hE := congrArg (expand 2 (by decide)) dissection_even_mul
  have hO := congrArg (expand 2 (by decide)) dissection_odd_mul
  have hD : expand 2 (by decide) dissectionDenom =
      𝔣 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 8 ^ 2 * 𝔣 12 ^ 2 * 𝔣 24 ^ 2 := by
    simp (disch := decide) [dissectionDenom, map_mul, map_pow, expand_qEulerProduct]
  simp (disch := decide) only [map_mul, map_pow, expand_qEulerProduct] at hE hO
  apply (dissection_unit.map (expand 2 (by decide))).mul_left_cancel
  rw [hD]
  rw [hD] at hE hO
  linear_combination f1_mul_f3_two_dissection - hE + X * hO

private lemma dissection_product : dissectionEven * dissectionOdd = 𝔣 2 ^ 2 * 𝔣 6 ^ 2 := by
  apply (dissection_unit.pow 2).mul_left_cancel
  have hE := dissection_even_mul
  have hO := dissection_odd_mul
  dsimp only [dissectionDenom] at *
  linear_combination (𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2) *
    dissectionOdd * hE + (𝔣 1 ^ 2 * 𝔣 4 ^ 4 * 𝔣 6 ^ 6) * hO

private noncomputable def quotientInverse : ℤ⟦X⟧ := invOfUnit (𝔣 1 * 𝔣 2 * 𝔣 3) 1

private lemma quotient_inverse_mul : (𝔣 1 * 𝔣 2 * 𝔣 3) * quotientInverse = 1 := by
  apply mul_invOfUnit
  simp (disch := decide) [constantCoeff_qEulerProduct]

private lemma quotient_inverse_expand :
    (𝔣 2 * 𝔣 4 * 𝔣 6) * expand 2 (by decide) quotientInverse = 1 := by
  simpa (disch := decide) only [map_mul, expand_qEulerProduct, map_one] using
    congrArg (expand 2 (by decide)) quotient_inverse_mul

private lemma quotient_mod_four : red4 (regularCubicOverlinedSeries 3) =
    red4 ((𝔣 1 * 𝔣 3) ^ 2 * 𝔣 12 * expand 2 (by decide) quotientInverse) := by
  have hg := congrArg red4 (regularCubicOverlinedCount_generatingFunction (l := 3) (by decide))
  have hm : mk (regularCubicOverlinedCount 3) = regularCubicOverlinedSeries 3 := by
    ext n
    simp [regularCubicOverlinedCount]
  rw [hm] at hg
  simp only [map_mul, map_pow] at hg
  norm_num1 at hg
  have h4 := map_qEulerProduct_pow_mul_four_zmod_four 1 1 (by decide)
  norm_num1 at h4
  have hA : red4 (𝔣 2 * 𝔣 4 * 𝔣 6) * red4 (regularCubicOverlinedSeries 3) =
      red4 ((𝔣 1 * 𝔣 3) ^ 2 * 𝔣 12) := by
    apply (((isUnit_iff_constantCoeff (φ := 𝔣 2)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])).map red4).mul_left_cancel
    simp only [map_mul, map_pow]
    linear_combination red4 (𝔣 1) ^ 2 * hg -
      red4 (𝔣 4) * red4 (𝔣 6) * red4 (regularCubicOverlinedSeries 3) * h4
  apply ((((isUnit_iff_constantCoeff (φ := 𝔣 2)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])).mul
        ((isUnit_iff_constantCoeff (φ := 𝔣 4)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct]))).mul
    ((isUnit_iff_constantCoeff (φ := 𝔣 6)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])) |>.map red4).mul_left_cancel
  have hI := congrArg red4 quotient_inverse_expand
  simp only [map_mul, map_one] at hI
  simp only [map_mul, map_pow] at hA ⊢
  linear_combination hA - (red4 (𝔣 1) * red4 (𝔣 3)) ^ 2 * red4 (𝔣 12) * hI

private lemma odd_coeff_mod_four (m : ℕ) : regularCubicOverlinedCount 3 (2 * m + 1) ≡
    -2 * coeff m (dissectionEven * dissectionOdd * 𝔣 6 * quotientInverse) [ZMOD 4] := by
  have he : (𝔣 1 * 𝔣 3) ^ 2 * 𝔣 12 * expand 2 (by decide) quotientInverse =
      expand 2 (by decide) ((dissectionEven ^ 2 + X * dissectionOdd ^ 2) *
        𝔣 6 * quotientInverse) -
      2 * X * expand 2 (by decide) (dissectionEven * dissectionOdd * 𝔣 6 * quotientInverse) := by
    rw [dissection]
    simp (disch := decide) only [map_mul, map_add, map_pow, expand_X, expand_qEulerProduct]
    ring
  have hc := congrArg (coeff (2 * m + 1)) (quotient_mod_four.trans (congrArg red4 he))
  simp only [red4, coeff_map, Int.coe_castRingHom, map_sub, coeff_expand_of_not_dvd 2
    (by decide) _ (by omega : ¬ 2 ∣ 2 * m + 1)] at hc
  have ht : coeff (2 * m + 1) (2 * X * expand 2 (by decide)
      (dissectionEven * dissectionOdd * 𝔣 6 * quotientInverse)) =
      2 * coeff m (dissectionEven * dissectionOdd * 𝔣 6 * quotientInverse) := by
    rw [mul_assoc, coeff_ofNat_mul, X_mul, coeff_succ_mul_X]
    convert congrArg (2 * ·) (coeff_expand_mul 2 (by decide)
      (dissectionEven * dissectionOdd * 𝔣 6 * quotientInverse) m) using 1
  rw [ht] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by simpa [regularCubicOverlinedCount] using hc)

private noncomputable def pairInverse : ℤ⟦X⟧ := invOfUnit (𝔣 1 * 𝔣 3) 1

private lemma pair_inverse_mul : (𝔣 1 * 𝔣 3) * pairInverse = 1 := by
  apply mul_invOfUnit
  simp (disch := decide) [constantCoeff_qEulerProduct]

private lemma pair_inverse_expand :
    (𝔣 2 * 𝔣 6) * expand 2 (by decide) pairInverse = 1 := by
  simpa (disch := decide) only [map_mul, expand_qEulerProduct, map_one] using
    congrArg (expand 2 (by decide)) pair_inverse_mul

private lemma base_mod_four (n : ℕ) : regularCubicOverlinedCount 3 (8 * n + 3) ≡
    2 * coeff n (𝔣 4 * 𝔣 6) [ZMOD 4] := by
  have hpow (k : ℕ) (hk : 0 < k) : red2 (𝔣 (2 * k)) = red2 (𝔣 k) ^ 2 := by
    rw [← map_pow]
    ext j
    simp only [red2, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
    simpa [Nat.mul_comm] using (qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
      Nat.prime_two hk (by decide) (by decide) (by decide) j).symm
  have h2 := hpow 1 (by decide)
  have h4 := hpow 2 (by decide)
  have h6 := hpow 3 (by decide)
  have h12 := hpow 6 (by decide)
  have h24 := hpow 12 (by decide)
  norm_num1 at h2 h4 h6 h12 h24
  rw [h2, ← pow_mul] at h4
  rw [h6, ← pow_mul] at h12
  rw [h12, ← pow_mul] at h24
  have hQ := congrArg red2 quotient_inverse_mul
  have hK := congrArg red2 pair_inverse_mul
  have hE := congrArg red2 dissection_even_mul
  have hO := congrArg red2 dissection_odd_mul
  simp only [map_mul, map_pow, map_one, dissectionDenom, h2, h4, h6, h12] at hQ hK hE hO
  have r1 : red2 (dissectionEven * dissectionOdd * 𝔣 6 * quotientInverse) =
      red2 (𝔣 1 * 𝔣 3 ^ 5) := by
    rw [dissection_product]
    apply ((((isUnit_iff_constantCoeff (φ := 𝔣 1)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])).mul
        ((isUnit_iff_constantCoeff (φ := 𝔣 2)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct]))).mul
      ((isUnit_iff_constantCoeff (φ := 𝔣 3)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])) |>.map red2).mul_left_cancel
    simp only [map_mul, map_pow, h2, h6]
    linear_combination red2 (𝔣 1) ^ 4 * red2 (𝔣 3) ^ 6 * hQ
  have r2 : red2 (dissectionOdd * 𝔣 6) = red2 (𝔣 24 * pairInverse) := by
    apply ((dissection_unit.mul (((isUnit_iff_constantCoeff (φ := 𝔣 1)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])).mul
      ((isUnit_iff_constantCoeff (φ := 𝔣 3)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])))).map red2).mul_left_cancel
    simp only [map_mul, map_pow, dissectionDenom, h2, h4, h6, h12, h24]
    linear_combination (red2 (𝔣 1) * red2 (𝔣 3)) * red2 (𝔣 3) ^ 2 * hO -
      (red2 (𝔣 1) * (red2 (𝔣 1) ^ 2) ^ 2 * red2 (𝔣 3) *
        (red2 (𝔣 1) ^ 4) ^ 2 * (red2 (𝔣 3) ^ 2) ^ 2 * (red2 (𝔣 3) ^ 4) ^ 2) *
        red2 (𝔣 3) ^ 8 * hK
  have r3 : red2 (𝔣 12 * dissectionEven * pairInverse) = red2 (𝔣 4 * 𝔣 6) := by
    apply ((dissection_unit.mul (((isUnit_iff_constantCoeff (φ := 𝔣 1)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])).mul
      ((isUnit_iff_constantCoeff (φ := 𝔣 3)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])))).map red2).mul_left_cancel
    simp only [map_mul, map_pow, dissectionDenom, h2, h4, h6, h12]
    linear_combination red2 (𝔣 3) ^ 4 * (red2 (𝔣 1) * red2 (𝔣 3)) * red2 pairInverse * hE +
      red2 (𝔣 3) ^ 4 * (red2 (𝔣 1) ^ 2 * (red2 (𝔣 1) ^ 4) ^ 4 *
        (red2 (𝔣 3) ^ 2) ^ 6) * hK
  have hp5 : red2 (𝔣 1 * 𝔣 3 ^ 5) =
      red2 (expand 2 (by decide) (dissectionEven * 𝔣 6) -
        X * expand 2 (by decide) (dissectionOdd * 𝔣 6)) := by
    have he : expand 2 (by decide) (dissectionEven * 𝔣 6) -
        X * expand 2 (by decide) (dissectionOdd * 𝔣 6) = (𝔣 1 * 𝔣 3) * 𝔣 12 := by
      rw [dissection]
      simp (disch := decide) only [map_mul, expand_qEulerProduct]
      ring
    rw [he]
    simp only [map_mul, h12, map_pow]
    ring
  have hK2 : red2 pairInverse = red2 ((𝔣 1 * 𝔣 3) * expand 2 (by decide) pairInverse) := by
    apply ((((isUnit_iff_constantCoeff (φ := 𝔣 1)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])).mul
        ((isUnit_iff_constantCoeff (φ := 𝔣 3)).mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct]))).map red2).mul_left_cancel
    have hi := congrArg red2 pair_inverse_expand
    simp only [map_mul, map_one, h2, h6] at hi
    simp only [map_mul]
    linear_combination hK - hi
  have hpair : red2 (𝔣 24 * pairInverse) =
      red2 (expand 2 (by decide) (𝔣 12 * dissectionEven * pairInverse) -
        X * expand 2 (by decide) (𝔣 12 * dissectionOdd * pairInverse)) := by
    have he : expand 2 (by decide) (𝔣 12 * dissectionEven * pairInverse) -
        X * expand 2 (by decide) (𝔣 12 * dissectionOdd * pairInverse) =
        𝔣 24 * (𝔣 1 * 𝔣 3) * expand 2 (by decide) pairInverse := by
      rw [dissection]
      simp (disch := decide) only [map_mul, expand_qEulerProduct]
      ring
    rw [he]
    simp only [map_mul]
    rw [hK2]
    simp only [map_mul]
    ring
  have c1 := congrArg (coeff (4 * n + 1)) r1
  have c2 := congrArg (coeff (4 * n + 1)) hp5
  have c3 := congrArg (coeff (2 * n)) r2
  have c4 := congrArg (coeff (2 * n)) hpair
  have c5 := congrArg (coeff n) r3
  have hodd : coeff (4 * n + 1) (X * expand 2 (by decide) (dissectionOdd * 𝔣 6)) =
      coeff (2 * n) (dissectionOdd * 𝔣 6) := by
    rw [X_mul, coeff_succ_mul_X]
    rw [show 4 * n = 2 * (2 * n) by ring, coeff_expand_mul]
  have heven : coeff (2 * n) (X * expand 2 (by decide)
      (𝔣 12 * dissectionOdd * pairInverse)) = 0 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, X_mul, coeff_succ_mul_X,
        coeff_expand_of_not_dvd 2 (by decide) _ (by omega : ¬ 2 ∣ 2 * n + 1)]
  simp only [red2, coeff_map, Int.coe_castRingHom] at c1 c2 c3 c4 c5
  rw [map_sub, coeff_expand_of_not_dvd 2 (by decide) _
    (by omega : ¬ 2 ∣ 4 * n + 1), hodd] at c2
  rw [map_sub, coeff_expand_mul, heven] at c4
  have c := odd_coeff_mod_four (4 * n + 1)
  rw [show 2 * (4 * n + 1) + 1 = 8 * n + 3 by ring] at c
  have d1 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp c1
  have d2 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp c2
  have d3 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp c3
  have d4 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp c4
  have d5 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp c5
  unfold Int.ModEq at *
  omega

private lemma reconstruct_pentagonal (m x : ℕ) (hx : x ^ 2 = 24 * m + 1) :
    m ∈ Set.range pentagonal := by
  have hr : x % 6 = 1 ∨ x % 6 = 5 := by
    have h : (x % 6) ^ 2 % 6 = 1 := by
      rw [← Nat.pow_mod, hx]
      omega
    have hl := Nat.mod_lt x (by decide : 0 < 6)
    generalize x % 6 = r at *
    interval_cases r <;> norm_num at *
  rcases hr with hr | hr
  · refine ⟨-(x / 6 : ℕ), ?_⟩
    have hd : x = 6 * (x / 6) + 1 := by omega
    have hp := two_mul_natCast_pentagonal_neg (x / 6 : ℕ)
    have hxi : (x : ℤ) ^ 2 = 24 * (m : ℤ) + 1 := by exact_mod_cast hx
    have hdi : (x : ℤ) = 6 * (x / 6 : ℕ) + 1 := by exact_mod_cast hd
    apply Int.natCast_inj.mp
    nlinarith
  · refine ⟨(x / 6 : ℕ) + 1, ?_⟩
    have hd : x = 6 * (x / 6) + 5 := by omega
    have hp := two_mul_natCast_pentagonal ((x / 6 : ℕ) + 1)
    have hxi : (x : ℤ) ^ 2 = 24 * (m : ℤ) + 1 := by exact_mod_cast hx
    have hdi : (x : ℤ) = 6 * (x / 6 : ℕ) + 5 := by exact_mod_cast hd
    apply Int.natCast_inj.mp
    nlinarith

private lemma pentagonal_completed_square (z : ℤ) :
    24 * pentagonal z + 1 = (6 * z - 1).natAbs ^ 2 := by
  apply Int.natCast_inj.mp
  push_cast
  rw [sq_abs]
  linear_combination 12 * two_mul_natCast_pentagonal z

private noncomputable def squareSeries (k : ℕ) (hk : k ≠ 0) : (ZMod 2)⟦X⟧ :=
  expand k hk (X * expand 24 (by decide) (red2 (𝔣 1)))

private lemma squareSeries_coeff (k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    coeff n (squareSeries k hk) =
      if k ∣ n ∧ n / k % 24 = 1 ∧ IsSquare (n / k) then 1 else 0 := by
  classical
  rw [squareSeries, coeff_expand]
  by_cases hd : k ∣ n
  · rw [ite_eq_left hd]
    generalize n / k = m
    cases m with
    | zero => simp
    | succ m =>
      rw [X_mul, coeff_succ_mul_X, coeff_expand]
      by_cases hm : 24 ∣ m
      · obtain ⟨j, rfl⟩ := hm
        rw [ite_eq_left (dvd_mul_right 24 j), Nat.mul_div_cancel_left _ (by decide),
          red2, coeff_map,
          qEulerProduct_one]
        by_cases hj : j ∈ Set.range pentagonal
        · obtain ⟨z, rfl⟩ := hj
          have hs : IsSquare (24 * pentagonal z + 1) := by
            rw [pentagonal_completed_square]
            exact ⟨(6 * z - 1).natAbs, by ring⟩
          simp [hs, hd, show (-1 : ZMod 2) = 1 by decide]
        · have hs : ¬ IsSquare (24 * j + 1) := by
            rintro ⟨x, hx⟩
            exact hj (reconstruct_pentagonal j x (by simpa [pow_two, eq_comm] using hx))
          simp [coeff_pentagonalSeries_eq_zero ℤ hj, hd, hs]
      · have hr : (m + 1) % 24 ≠ 1 := by omega
        simp [hm, hd, hr]
  · simp [hd]

private lemma square_residue (r : ℕ) (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) :
    r ^ 2 ≡ 1 [MOD 24] := by
  have h : r % 24 % 2 ≠ 0 ∧ r % 24 % 3 ≠ 0 := by omega
  change r ^ 2 % 24 = 1
  rw [Nat.pow_mod]
  have hl := Nat.mod_lt r (by decide : 0 < 24)
  generalize r % 24 = j at *
  interval_cases j <;> norm_num at *

private lemma scaled_squareSeries (p : ℕ) [Fact p.Prime] (hs : p ^ 2 ≡ 1 [MOD 24])
    (k : ℕ) (hk : k ≠ 0) (hk24 : k ∣ 24) (n : ℕ) :
    coeff (p ^ 2 * n) (squareSeries k hk) = coeff n (squareSeries k hk) := by
  by_cases hd : k ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_left_comm]
    have hr : (p ^ 2 * m) % 24 = m % 24 := by
      simpa [Nat.ModEq] using hs.mul_right m
    have ht : IsSquare (p ^ 2 * m) ↔ IsSquare m := by
      constructor
      · rintro ⟨x, hx⟩
        have hp : p.Prime := Fact.out
        have hd : p ∣ x * x := hx ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) m
        obtain ⟨y, rfl⟩ := (hp.dvd_mul.mp hd).elim id id
        refine ⟨y, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ 2 by have := hp.pos; positivity)
        linear_combination hx
      · rintro ⟨y, rfl⟩
        exact ⟨p * y, by ring⟩
    simp only [squareSeries_coeff, dvd_mul_right, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk),
      true_and, hr, ht]
  · have hm := (hs.of_dvd hk24).mul_right n
    have hp : ¬ k ∣ p ^ 2 * n := by
      have hr : (p ^ 2 * n) % k = n % k := by simpa [Nat.ModEq] using hm
      exact fun h ↦ hd (Nat.dvd_of_mod_eq_zero (by rw [← hr]; exact Nat.mod_eq_zero_of_dvd h))
    simp [squareSeries_coeff, hd, hp]

private lemma squareSeries_nonzero (k : ℕ) (hk : k ≠ 0) (n : ℕ)
    (hn : coeff n (squareSeries k hk) ≠ 0) : ∃ x : ℕ, n = k * x ^ 2 := by
  rw [squareSeries_coeff] at hn
  split_ifs at hn with h
  · obtain ⟨x, hx⟩ := h.2.2
    refine ⟨x, ?_⟩
    have hd := Nat.div_mul_cancel h.1
    rw [hx] at hd
    simpa [pow_two, Nat.mul_comm] using hd.symm
  · contradiction

private lemma norm_coordinates (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hleg : legendreSym p (-6) = -1) (x y : ℕ) (hd : p ∣ 4 * x ^ 2 + 6 * y ^ 2) :
    p ∣ x ∧ p ∣ y := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (fun h ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    apply (legendreSym.eq_neg_one_iff p).mp hleg
    refine ⟨2 * (x : ZMod p) / y, ?_⟩
    push_cast
    field_simp
    linear_combination -hz
  have hx : (x : ZMod p) = 0 := by
    have hsq : ((2 : ZMod p) * x) ^ 2 = 0 := by
      rw [hy] at hz
      linear_combination hz
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left h2
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hx, (ZMod.natCast_eq_zero_iff _ _).mp hy⟩

private noncomputable def normSeries : (ZMod 2)⟦X⟧ :=
  squareSeries 4 (by decide) * squareSeries 6 (by decide)

private lemma norm_descent (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hs : p ^ 2 ≡ 1 [MOD 24]) (hleg : legendreSym p (-6) = -1) (n : ℕ) (hn : p ∣ n) :
    coeff n normSeries = coeff n (expand (p ^ 2) (by have := (Fact.out : p.Prime).pos; positivity)
      normSeries) := by
  rw [normSeries, map_mul (expand (p ^ 2) _) _ _, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hsum := Finset.mem_antidiagonal.mp hij
  by_cases h : p ^ 2 ∣ i ∧ p ^ 2 ∣ j
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul,
      scaled_squareSeries p hs 4 (by decide) (by decide),
      scaled_squareSeries p hs 6 (by decide) (by decide)]
  · have hzero : coeff i (squareSeries 4 (by decide)) *
        coeff j (squareSeries 6 (by decide)) = 0 := by
      by_contra hz
      obtain ⟨x, rfl⟩ := squareSeries_nonzero 4 (by decide) i (left_ne_zero_of_mul hz)
      obtain ⟨y, rfl⟩ := squareSeries_nonzero 6 (by decide) j (right_ne_zero_of_mul hz)
      obtain ⟨hx, hy⟩ := norm_coordinates p hp hleg x y (hsum ▸ hn)
      exact h ⟨dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _,
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) _⟩
    rw [hzero, eq_comm]
    by_cases hi : p ^ 2 ∣ i
    · rw [coeff_expand_of_not_dvd _ _ _ (show ¬ p ^ 2 ∣ j from fun hj ↦ h ⟨hi, hj⟩), mul_zero]
    · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]

private lemma norm_iteration (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hs : p ^ 2 ≡ 1 [MOD 24]) (hleg : legendreSym p (-6) = -1) (δ n : ℕ) :
    coeff (p ^ (2 * δ) * n) normSeries = coeff n normSeries := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [show p ^ (2 * (δ + 1)) * n = p ^ 2 * (p ^ (2 * δ) * n) by
      rw [Nat.mul_succ, pow_add]; ring]
    rw [norm_descent p hp hs hleg _ (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _),
      coeff_expand_mul, ih]

private lemma norm_coeff (n : ℕ) : coeff (24 * n + 10) normSeries =
    ((coeff n (𝔣 4 * 𝔣 6) : ℤ) : ZMod 2) := by
  have hs : normSeries = expand 24 (by decide) (red2 (𝔣 4 * 𝔣 6)) * X ^ 10 := by
    rw [normSeries, squareSeries, squareSeries, map_mul, map_mul, expand_X, expand_X]
    have h4 : expand 4 (by decide) (expand 24 (by decide) (red2 (𝔣 1))) =
        expand 24 (by decide) (red2 (𝔣 4)) := by
      rw [qEulerProduct_eq_expand 4 (by decide), ← qEulerProduct_one, map_expand,
        ← expand_mul, ← expand_mul]
    have h6 : expand 6 (by decide) (expand 24 (by decide) (red2 (𝔣 1))) =
        expand 24 (by decide) (red2 (𝔣 6)) := by
      rw [qEulerProduct_eq_expand 6 (by decide), ← qEulerProduct_one, map_expand,
        ← expand_mul, ← expand_mul]
    rw [h4, h6, map_mul, map_mul]
    ring
  rw [hs, coeff_mul_X_pow, coeff_expand_mul]
  rfl

private lemma base_mod_twelve (n : ℕ) : regularCubicOverlinedCount 3 (8 * n + 3) ≡
    6 * coeff n (𝔣 4 * 𝔣 6) [ZMOD 12] := by
  have h3 := count_mod_three (8 * n + 3) (by omega)
  have h4 := base_mod_four n
  unfold Int.ModEq at *
  omega

private lemma count_from_norm (k : ℕ) (hk : k % 8 = 3) (v : ℤ)
    (hv : coeff (3 * k + 1) normSeries = (v : ZMod 2)) :
    regularCubicOverlinedCount 3 k ≡ 6 * v [ZMOD 12] := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 8 * n + 3 := ⟨k / 8, by omega⟩
  rw [show 3 * (8 * n + 3) + 1 = 24 * n + 10 by ring, norm_coeff] at hv
  have h := base_mod_twelve n
  have he := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hv
  unfold Int.ModEq at *
  omega

/-- **Congruences modulo 12 for 3-regular cubic partitions with odd parts overlined.** Let
$a_3(n)$ be the number of $3$-regular cubic partitions of $n$ with odd parts overlined, and let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Let $p \ge 5$ be a prime with Legendre symbol
$\left(\frac{-6}{p}\right) = -1$, and let $\delta \ge 0$. Then for every $n \ge 0$,
$$a_3\left(8p^{2\delta} n + \frac{10p^{2\delta} - 1}{3}\right) \equiv 6c_n \pmod{12},$$
where $c_n$ is the coefficient of $q^n$ in $f_4 f_6$, and for all $n \ge 0$ and all $t$ with
$1 \le t \le p - 1$,
$$a_3\left(8p^{2\delta+2} n + 8p^{2\delta+1} t + \frac{10p^{2\delta+2} - 1}{3}\right)
\equiv 0 \pmod{12}.$$
The divisions by $3$ are exact.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 6,
eqs. (26), (27) (`integers-2024-A101-thm-6`). -/
public theorem regularCubicOverlinedCount_three_prime_mod_twelve (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hleg : legendreSym p (-6) = -1) (δ : ℕ) :
    (∀ n : ℕ, regularCubicOverlinedCount 3 (8 * p ^ (2 * δ) * n + (10 * p ^ (2 * δ) - 1) / 3) ≡
        6 * coeff n (𝔣 4 * 𝔣 6) [ZMOD 12]) ∧
      ∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 3 (8 * p ^ (2 * δ + 2) * n + 8 * p ^ (2 * δ + 1) * t +
          (10 * p ^ (2 * δ + 2) - 1) / 3) ≡ 0 [ZMOD 12]
    := by
  have prime : p.Prime := Fact.out
  have h2 : p % 2 ≠ 0 := by
    intro h
    have := prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hs := square_residue p h2 h3
  have hP : p ^ (2 * δ) ≡ 1 [MOD 24] := by simpa [pow_mul] using hs.pow δ
  have hQ : p ^ (2 * δ + 2) ≡ 1 [MOD 24] := by
    rw [show 2 * δ + 2 = 2 * (δ + 1) by ring]
    simpa [pow_mul] using hs.pow (δ + 1)
  constructor
  · intro n
    let P := p ^ (2 * δ)
    have hr : P % 24 = 1 := hP
    have hB : 3 * ((10 * P - 1) / 3) + 1 = 10 * P := by omega
    change regularCubicOverlinedCount 3 (8 * P * n + (10 * P - 1) / 3) ≡ _ [ZMOD 12]
    apply count_from_norm _ (by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, zero_add]
      omega)
    have he : 3 * (8 * P * n + (10 * P - 1) / 3) + 1 = P * (24 * n + 10) := by
      linear_combination hB
    change coeff (3 * (8 * P * n + (10 * P - 1) / 3) + 1) normSeries = _
    rw [he, norm_iteration p hp hs hleg δ, norm_coeff]
  · intro n t ht hlt
    let P := p ^ (2 * δ)
    let Q := p ^ (2 * δ + 2)
    let m := p * (24 * n + 10) + 24 * t
    have hr : Q % 24 = 1 := hQ
    have hB : 3 * ((10 * Q - 1) / 3) + 1 = 10 * Q := by omega
    have hpow1 : p ^ (2 * δ + 1) = P * p := by simp [P, pow_add]
    have hpow2 : Q = P * p ^ 2 := by simp [P, Q, pow_add]
    have he : 3 * (8 * Q * n + 8 * p ^ (2 * δ + 1) * t + (10 * Q - 1) / 3) + 1 =
        P * (p * m) := by
      calc
        _ = 24 * Q * n + 24 * p ^ (2 * δ + 1) * t + 10 * Q := by linear_combination hB
        _ = P * (p * m) := by rw [hpow1, hpow2]; dsimp only [m]; ring
    have h24 : ¬ p ∣ 24 := by
      intro hd
      have h := hs.of_dvd hd
      change p ^ 2 % p = 1 % p at h
      rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by decide)), Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hm : ¬ p ∣ m := by
      intro hm
      have hbase : p ∣ p * (24 * n + 10) := dvd_mul_right _ _
      have hprod : p ∣ 24 * t := by
        simpa [m] using (Nat.dvd_sub hm hbase)
      rcases prime.dvd_mul.mp hprod with h | h
      · exact h24 h
      · have := Nat.le_of_dvd (by omega : 0 < t) h
        omega
    have hpm : ¬ p ^ 2 ∣ p * m := by
      intro h
      obtain ⟨j, hj⟩ := h
      have hp0 : 0 < p := prime.pos
      have he : m = p * j := by
        apply Nat.eq_of_mul_eq_mul_left hp0
        linear_combination hj
      exact hm ⟨j, he⟩
    change regularCubicOverlinedCount 3
      (8 * Q * n + 8 * p ^ (2 * δ + 1) * t + (10 * Q - 1) / 3) ≡ 0 [ZMOD 12]
    apply count_from_norm _ (by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, zero_add]
      omega) 0
    rw [he, norm_iteration p hp hs hleg δ,
      norm_descent p hp hs hleg (p * m) (dvd_mul_right _ _),
      coeff_expand_of_not_dvd _ _ _ hpm]
    rfl

end

end MetaMathlibExt
