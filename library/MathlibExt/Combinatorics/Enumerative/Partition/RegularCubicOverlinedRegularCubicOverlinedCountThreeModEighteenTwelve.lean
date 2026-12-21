/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3SqDivF1SqTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# Congruences modulo 18 and 12 for 3-regular cubic partitions

The odd coefficients of the regular cubic Euler quotient are extracted using the
2-dissection of `f₃²/f₁²`. Signed Euler products and prime-power congruences give
divisibility by 9 at indices `4n + 2` and by 3 away from multiples of 4. The
2-dissections of `f₁f₃` and `1/(f₁f₃)` give parity at indices `8n + 5` and `8n + 7`.

Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Corollary 1,
eqs. (39)–(41).
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

private noncomputable def inverseEuler (k : ℕ) : ℤ⟦X⟧ := invOfUnit (𝔣 k) 1

private lemma inverseEuler_mul (k : ℕ) (hk : 0 < k) : inverseEuler k * 𝔣 k = 1 := by
  exact invOfUnit_mul _ _ (constantCoeff_qEulerProduct hk)

private lemma euler_isUnit (k : ℕ) (hk : 0 < k) : IsUnit (𝔣 k) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

private lemma expand_inverseEuler (a k : ℕ) (ha : a ≠ 0) (hk : 0 < k) :
    expand a ha (inverseEuler k) = inverseEuler (a * k) := by
  apply (euler_isUnit (a * k) (Nat.mul_pos (Nat.pos_of_ne_zero ha) hk)).mul_right_cancel
  rw [inverseEuler_mul _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) hk),
    ← expand_qEulerProduct a k ha (Nat.ne_of_gt hk), ← map_mul, inverseEuler_mul k hk, map_one]

private noncomputable def cubicRatio : ℤ⟦X⟧ := 𝔣 3 * inverseEuler 1 ^ 3

private lemma cubicRatio_mul : cubicRatio * 𝔣 1 ^ 3 = 𝔣 3 := by
  calc
    _ = 𝔣 3 * (inverseEuler 1 * 𝔣 1) ^ 3 := by unfold cubicRatio; ring
    _ = _ := by rw [inverseEuler_mul 1 (by decide)]; ring

private lemma cubicRatio_lift : ∃ G : ℤ⟦X⟧, cubicRatio = 1 + 3 * G := by
  have hd (n : ℕ) : (3 : ℤ) ∣ coeff n (𝔣 3 - 𝔣 1 ^ 3) := by
    have h := qEulerProduct_iterated_primePower_congruence 3 1 1 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) n
    simpa [Int.modEq_iff_dvd] using h
  choose g hg using hd
  have hseries : 𝔣 3 - 𝔣 1 ^ 3 = 3 * mk g := by
    ext n
    simpa using hg n
  refine ⟨mk g * inverseEuler 1 ^ 3, ?_⟩
  have hmul := congrArg (· * inverseEuler 1 ^ 3) hseries
  have hi : 𝔣 1 ^ 3 * inverseEuler 1 ^ 3 = 1 := by
    rw [← mul_pow, mul_comm, inverseEuler_mul 1 (by decide), one_pow]
  dsimp only [cubicRatio]
  linear_combination hmul + hi

private lemma map_square (k : ℕ) (hk : 0 < k) :
    map (Int.castRingHom (ZMod 2)) (𝔣 k) ^ 2 =
      map (Int.castRingHom (ZMod 2)) (𝔣 (2 * k)) := by
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
  simpa [mul_comm k] using qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
    (by decide) hk (by decide) (by decide) (by decide) n

private lemma map_ninth :
    map (Int.castRingHom (ZMod 9)) (𝔣 2) ^ 9 =
      map (Int.castRingHom (ZMod 9)) (𝔣 6) ^ 3 := by
  ext n
  simp only [← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 9).mpr
  simpa using qEulerProduct_iterated_primePower_congruence 3 2 2 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) n

private lemma signed_euler_three : rescale (-1 : ℤ) (𝔣 3) * 𝔣 3 * 𝔣 12 = 𝔣 6 ^ 3 := by
  have hc (F : ℤ⟦X⟧) : expand 3 (by decide) (rescale (-1 : ℤ) F) =
      rescale (-1 : ℤ) (expand 3 (by decide) F) := by
    ext n
    by_cases hn : 3 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [coeff_expand_mul, coeff_rescale, coeff_rescale, coeff_expand_mul, pow_mul]
      norm_num
    · rw [coeff_expand_of_not_dvd _ _ _ hn, coeff_rescale,
        coeff_expand_of_not_dvd _ _ _ hn, mul_zero]
  have h := congrArg (expand 3 (by decide)) rescale_neg_one_qEulerProduct_identity
  simpa only [map_mul, map_pow, hc, expand_qEulerProduct 3 1 (by decide) (by decide),
    expand_qEulerProduct 3 4 (by decide) (by decide),
    expand_qEulerProduct 3 2 (by decide) (by decide)] using h

private lemma cubicRatio_signed : cubicRatio * rescale (-1 : ℤ) cubicRatio *
    𝔣 12 * 𝔣 2 ^ 9 = 𝔣 6 ^ 3 * 𝔣 4 ^ 3 := by
  have h := congrArg (rescale (-1 : ℤ)) cubicRatio_mul
  simp only [map_mul, map_pow] at h
  have hs := rescale_neg_one_qEulerProduct_identity
  calc
    _ = (cubicRatio * 𝔣 1 ^ 3) *
        (rescale (-1 : ℤ) cubicRatio * rescale (-1 : ℤ) (𝔣 1) ^ 3) *
        𝔣 12 * 𝔣 4 ^ 3 := by rw [show 𝔣 2 ^ 9 = (𝔣 2 ^ 3) ^ 3 by ring, ← hs]; ring
    _ = _ := by rw [cubicRatio_mul, h, mul_comm (𝔣 3), signed_euler_three]

private lemma cubicRatio_norm_mod_nine :
    map (Int.castRingHom (ZMod 9)) cubicRatio *
      map (Int.castRingHom (ZMod 9)) (rescale (-1 : ℤ) cubicRatio) *
      map (Int.castRingHom (ZMod 9)) (𝔣 12) =
      map (Int.castRingHom (ZMod 9)) (𝔣 4) ^ 3 := by
  let ρ := map (Int.castRingHom (ZMod 9))
  have hunit (k : ℕ) (hk : 0 < k) : IsUnit (ρ (𝔣 k)) := (euler_isUnit k hk).map ρ
  apply ((hunit 6 (by decide)).pow 3).mul_right_cancel
  conv_lhs => rw [← map_ninth]
  have h := congrArg ρ cubicRatio_signed
  simp only [map_mul, map_pow] at h
  convert h using 1; ring

private lemma cubicRatio_coeff_nine (n : ℕ) : (9 : ℤ) ∣ coeff (4 * n + 2) cubicRatio := by
  let ρ := map (Int.castRingHom (ZMod 9))
  let A := ρ cubicRatio
  let T := ρ (rescale (-1 : ℤ) cubicRatio)
  obtain ⟨G, hG⟩ := cubicRatio_lift
  have hA : A = 1 + 3 * ρ G := by
    simpa only [A, map_add, map_mul, map_one, map_ofNat] using congrArg ρ hG
  have hT : T = 1 + 3 * ρ (rescale (-1 : ℤ) G) := by
    simpa only [T, map_add, map_mul, map_one, map_ofNat] using
      congrArg (fun F ↦ ρ (rescale (-1 : ℤ) F)) hG
  have hz : (9 : (ZMod 9)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 9))
      (show (9 : ZMod 9) = 0 by decide)
  have hlin : A * T = A + T - 1 := by rw [hA, hT]; ring_nf; rw [hz, mul_zero, add_zero]
  have hunit (k : ℕ) (hk : 0 < k) : IsUnit (ρ (𝔣 k)) := (euler_isUnit k hk).map ρ
  have hshape : A + T - 1 = ρ (expand 4 (by decide) (𝔣 1 ^ 3 * inverseEuler 3)) := by
    rw [← hlin, map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_inverseEuler 4 3 (by decide) (by decide)]
    apply (hunit 12 (by decide)).mul_right_cancel
    calc
      _ = ρ (𝔣 4) ^ 3 := cubicRatio_norm_mod_nine
      _ = _ := by
        simp only [map_mul, map_pow]
        rw [mul_assoc, ← map_mul, inverseEuler_mul 12 (by decide), map_one, mul_one]
  have hcoeff := congrArg (coeff (4 * n + 2)) hshape
  have hn : ¬ 4 ∣ 4 * n + 2 := by omega
  have hp : (-1 : ℤ) ^ (4 * n + 2) = 1 := by
    exact (show Even (4 * n + 2) from ⟨2 * n + 1, by omega⟩).neg_one_pow
  have he : (2 : ZMod 9) * ((coeff (R := ℤ) (4 * n + 2) cubicRatio) : ZMod 9) = 0 := by
    dsimp only [A, T, ρ] at hcoeff
    simpa only [map_sub, map_add, coeff_map, Int.coe_castRingHom, coeff_rescale, hp,
      one_mul, coeff_one, ite_eq_right (show 4 * n + 2 ≠ 0 by omega), sub_zero,
      coeff_expand_of_not_dvd _ _ _ hn, Int.cast_zero, two_mul] using hcoeff
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  calc
    ((coeff (R := ℤ) (4 * n + 2) cubicRatio) : ZMod 9) =
        5 * (2 * ((coeff (R := ℤ) (4 * n + 2) cubicRatio) : ZMod 9)) := by
      rw [show 5 * (2 * ((coeff (R := ℤ) (4 * n + 2) cubicRatio) : ZMod 9)) =
        (10 : ZMod 9) * ((coeff (R := ℤ) (4 * n + 2) cubicRatio) : ZMod 9) by ring,
        show (10 : ZMod 9) = 1 by decide, one_mul]
    _ = 0 := by rw [he, mul_zero]

private noncomputable def oddSeries : ℤ⟦X⟧ := cubicRatio * 𝔣 4 * 𝔣 12

private lemma oddSeries_coeff_nine (n : ℕ) : (9 : ℤ) ∣ coeff (4 * n + 2) oddSeries := by
  rw [oddSeries, mul_assoc, coeff_mul]
  apply Finset.dvd_sum
  intro p hp
  have hsum := Finset.mem_antidiagonal.mp hp
  by_cases hdiv : 4 ∣ p.2
  · obtain ⟨m, hm⟩ := hdiv
    have hi : p.1 = 4 * (n - m) + 2 := by omega
    rw [hi]
    exact dvd_mul_of_dvd_left (cubicRatio_coeff_nine _) _
  · have hE : 𝔣 4 * 𝔣 12 = expand 4 (by decide) (𝔣 1 * 𝔣 3) := by
      simp only [map_mul, expand_qEulerProduct 4 1 (by decide) (by decide),
        expand_qEulerProduct 4 3 (by decide) (by decide)]
    rw [hE, coeff_expand_of_not_dvd _ _ _ hdiv, mul_zero]
    exact dvd_zero _

private lemma oddSeries_mod_three (n : ℕ) : coeff n oddSeries ≡
    coeff n (expand 4 (by decide) (𝔣 1 * 𝔣 3)) [ZMOD 3] := by
  obtain ⟨G, hG⟩ := cubicRatio_lift
  have hE : 𝔣 4 * 𝔣 12 = expand 4 (by decide) (𝔣 1 * 𝔣 3) := by
    simp only [map_mul, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 3 (by decide) (by decide)]
  have h : oddSeries = 𝔣 4 * 𝔣 12 + 3 * (G * 𝔣 4 * 𝔣 12) := by
    unfold oddSeries
    rw [hG]
    ring
  rw [h, map_add, hE, coeff_ofNat_mul]
  unfold Int.ModEq
  omega

private lemma oddSeries_coeff_three (n : ℕ) (hn : ¬ 4 ∣ n) : (3 : ℤ) ∣ coeff n oddSeries := by
  have h := oddSeries_mod_three n
  rw [coeff_expand_of_not_dvd _ _ _ hn, Int.modEq_zero_iff_dvd] at h
  exact h

private lemma odd_coefficient (n : ℕ) : regularCubicOverlinedCount 3 (2 * n + 1) =
    2 * coeff n oddSeries := by
  let E := 𝔣 2 ^ 3 * 𝔣 6 ^ 3 * inverseEuler 1 ^ 4 * inverseEuler 4 * inverseEuler 12
  have hseries : regularCubicOverlinedSeries 3 = expand 2 (by decide) E +
      2 * X * expand 2 (by decide) oddSeries := by
    let K := FractionRing ℤ⟦X⟧
    let φ : ℤ⟦X⟧ →+* K := algebraMap ℤ⟦X⟧ K
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    have hn (k : ℕ) (hk : 0 < k) : φ (𝔣 k) ≠ 0 := by
      intro hzero
      exact (euler_isUnit k hk).ne_zero (hinj (by simpa only [map_zero] using hzero))
    have hJ (k : ℕ) (hk : 0 < k) : φ (inverseEuler k) = (φ (𝔣 k))⁻¹ := by
      apply (mul_right_cancel₀ (hn k hk))
      rw [inv_mul_cancel₀ (hn k hk), ← map_mul, inverseEuler_mul k hk, map_one]
    have hD : φ (invOfUnit (𝔣 1 ^ 2 * 𝔣 4 * 𝔣 6) 1) =
        (φ (𝔣 1) ^ 2 * φ (𝔣 4) * φ (𝔣 6))⁻¹ := by
      rw [← map_pow, ← map_mul, ← map_mul]
      have hu := (((euler_isUnit 1 (by decide)).pow 2).mul
        (euler_isUnit 4 (by decide))).mul (euler_isUnit 6 (by decide))
      have hnD : φ (𝔣 1 ^ 2 * 𝔣 4 * 𝔣 6) ≠ 0 := (hu.map φ).ne_zero
      apply (mul_right_cancel₀ hnD)
      rw [inv_mul_cancel₀ hnD, ← map_mul, invOfUnit_mul _ _
        (by simp [constantCoeff_qEulerProduct (by decide : 0 < 1),
          constantCoeff_qEulerProduct (by decide : 0 < 4),
          constantCoeff_qEulerProduct (by decide : 0 < 6)]), map_one]
    apply hinj
    simp only [E, oddSeries, cubicRatio, regularCubicOverlinedSeries, map_add, map_mul,
      map_pow, map_ofNat, expand_qEulerProduct 2 2 (by decide) (by decide),
      expand_qEulerProduct 2 6 (by decide) (by decide),
      expand_qEulerProduct 2 3 (by decide) (by decide),
      expand_qEulerProduct 2 4 (by decide) (by decide),
      expand_qEulerProduct 2 12 (by decide) (by decide),
      expand_inverseEuler 2 1 (by decide) (by decide),
      expand_inverseEuler 2 4 (by decide) (by decide),
      expand_inverseEuler 2 12 (by decide) (by decide), hD,
      hJ 2 (by decide), hJ 8 (by decide), hJ 24 (by decide)]
    have h := congrArg φ f3_sq_div_f1_sq_two_dissection
    simp only [map_mul, map_pow, map_add, map_ofNat] at h
    field_simp [hn 1 (by decide), hn 2 (by decide), hn 4 (by decide), hn 6 (by decide),
      hn 8 (by decide), hn 12 (by decide), hn 24 (by decide)]
    linear_combination h
  have h := congrArg (coeff (2 * n + 1)) hseries
  have hn : ¬ 2 ∣ 2 * n + 1 := by omega
  simpa [regularCubicOverlinedCount, coeff_expand_of_not_dvd _ _ _ hn,
    mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul, coeff_expand_mul] using h

/-- For every natural number `n`, the number of 3-regular cubic partitions of `8n + 1`
with odd parts overlined is congruent modulo six to twice the coefficient of `qⁿ` in the
product of the Euler products `f₁ f₃`. -/
public theorem regularCubicOverlinedCount_three_eight_mul_add_one (n : ℕ) :
    regularCubicOverlinedCount 3 (8 * n + 1) ≡ 2 * coeff n (𝔣 1 * 𝔣 3) [ZMOD 6] := by
  have h := oddSeries_mod_three (4 * n)
  rw [coeff_expand_mul] at h
  rw [show 8 * n + 1 = 2 * (4 * n) + 1 by omega, odd_coefficient]
  unfold Int.ModEq at *
  omega

private noncomputable def auxiliarySeries : ℤ⟦X⟧ := 𝔣 3 ^ 3 * 𝔣 12 * inverseEuler 1

private lemma auxiliarySeries_mod_two :
    map (Int.castRingHom (ZMod 2)) auxiliarySeries =
      map (Int.castRingHom (ZMod 2)) (𝔣 16 * 𝔣 12 * inverseEuler 8) +
        X * map (Int.castRingHom (ZMod 2)) (𝔣 4 * 𝔣 24 ^ 2 * inverseEuler 8) := by
  let ρ := map (Int.castRingHom (ZMod 2))
  let f (k : ℕ) := ρ (𝔣 k)
  let H := ρ auxiliarySeries
  let P := f 2 ^ 4 * f 4 * f 6 ^ 4 * f 8 * f 12 * f 24 ^ 2
  let N := f 2 ^ 2 * f 8 ^ 4 * f 12 ^ 6
  let M := f 4 ^ 6 * f 6 ^ 2 * f 24 ^ 4
  have hu (k : ℕ) (hk : 0 < k) : IsUnit (f k) := (euler_isUnit k hk).map ρ
  have hs (k : ℕ) (hk : 0 < k) : f k ^ 2 = f (2 * k) := map_square k hk
  have h4 : f 4 ^ 2 = f 8 := hs 4 (by decide)
  have h8 : f 8 ^ 2 = f 16 := hs 8 (by decide)
  have h12 : f 12 ^ 2 = f 24 := hs 12 (by decide)
  have hp (k : ℕ) (hk : 0 < k) : f k ^ 4 = f (2 * k) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs k hk]
  have hQ : P * f 8 = f 1 * f 3 * (N + X * M) := by
    have h := congrArg ρ one_div_f1_f3_two_dissection
    have hx : ρ X = X := map_X _
    simp only [map_mul, map_pow, map_add, hx] at h
    dsimp only [P, N, M, f]
    linear_combination h
  have hH : H * (f 1 * f 3) = f 12 ^ 2 := by
    have hi := congrArg ρ (inverseEuler_mul 1 (by decide))
    simp only [map_mul, map_one] at hi
    have h : H * (f 1 * f 3) = f 3 ^ 4 * f 12 := by
      dsimp only [H, auxiliarySeries, f]
      simp only [map_mul, map_pow]
      linear_combination ρ (𝔣 3) ^ 4 * ρ (𝔣 12) * hi
    rw [h, hp 3 (by decide), hs 6 (by decide)]
    ring
  have he : f 12 ^ 2 * N = P * (f 16 * f 12) := by
    dsimp only [P, N]
    rw [hp 2 (by decide), hp 6 (by decide), hs 2 (by decide)]
    simp only [← h4, ← h8, ← h12]
    ring
  have ho : f 12 ^ 2 * M = P * (f 4 * f 24 ^ 2) := by
    dsimp only [P, M]
    rw [hp 2 (by decide), hp 6 (by decide), hs 6 (by decide)]
    simp only [← h4, ← h12]
    ring
  have hP : IsUnit P := by
    dsimp only [P]
    exact (((((hu 2 (by decide)).pow 4).mul (hu 4 (by decide))).mul
      ((hu 6 (by decide)).pow 4)).mul (hu 8 (by decide))).mul
      (hu 12 (by decide)) |>.mul ((hu 24 (by decide)).pow 2)
  have hclear : H * f 8 = f 16 * f 12 + X * (f 4 * f 24 ^ 2) := by
    apply hP.mul_left_cancel
    calc
      P * (H * f 8) = H * (P * f 8) := by ring
      _ = H * (f 1 * f 3) * (N + X * M) := by rw [hQ]; ring
      _ = f 12 ^ 2 * (N + X * M) := by rw [hH]
      _ = _ := by rw [mul_add, he, show f 12 ^ 2 * (X * M) = X * (f 12 ^ 2 * M) by ring, ho]; ring
  apply (hu 8 (by decide)).mul_right_cancel
  simp only [map_mul, map_pow]
  have hi := congrArg ρ (inverseEuler_mul 8 (by decide))
  simp only [map_mul, map_one] at hi
  dsimp only [H, f] at hclear ⊢
  linear_combination hclear - (ρ (𝔣 16) * ρ (𝔣 12) +
    X * ρ (𝔣 4) * ρ (𝔣 24) ^ 2) * hi

private lemma oddSeries_mod_two :
    map (Int.castRingHom (ZMod 2)) oddSeries =
      map (Int.castRingHom (ZMod 2)) (𝔣 2 * 𝔣 6 * 𝔣 8) +
        X * expand 2 (by decide) (map (Int.castRingHom (ZMod 2)) auxiliarySeries) := by
  let ρ := map (Int.castRingHom (ZMod 2))
  let f (k : ℕ) := ρ (𝔣 k)
  let B := ρ oddSeries
  let P := f 2 * f 4 ^ 2 * f 6 * f 8 ^ 2 * f 12 ^ 2 * f 24 ^ 2
  let N := f 2 ^ 2 * f 8 ^ 4 * f 12 ^ 6
  let M := f 4 ^ 6 * f 6 ^ 2 * f 24 ^ 4
  have hu (k : ℕ) (hk : 0 < k) : IsUnit (f k) := (euler_isUnit k hk).map ρ
  have hs (k : ℕ) (hk : 0 < k) : f k ^ 2 = f (2 * k) := map_square k hk
  have h4 : f 4 ^ 2 = f 8 := hs 4 (by decide)
  have h8 : f 8 ^ 2 = f 16 := hs 8 (by decide)
  have h12 : f 12 ^ 2 = f 24 := hs 12 (by decide)
  have hB : B = f 1 * f 3 * f 12 := by
    apply ((hu 1 (by decide)).pow 3).mul_right_cancel
    have h := congrArg ρ cubicRatio_mul
    simp only [map_mul, map_pow] at h
    have hp : f 1 ^ 4 = f 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs 1 (by decide), hs 2 (by decide)]
    dsimp only [B, oddSeries, f]
    simp only [map_mul]
    change ρ cubicRatio * f 4 * f 12 * f 1 ^ 3 = f 1 * f 3 * f 12 * f 1 ^ 3
    rw [← hp]
    linear_combination f 1 ^ 4 * f 12 * h
  have hQ : B * P = f 12 * (N + X * M) := by
    rw [hB]
    have h := congrArg ρ f1_mul_f3_two_dissection
    have hx : ρ X = X := map_X _
    simp only [map_mul, map_pow, map_sub, hx] at h
    have hz : (2 : (ZMod 2)⟦X⟧) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 2))
        (show (2 : ZMod 2) = 0 by decide)
    have hneg : -(X : (ZMod 2)⟦X⟧) = X := by linear_combination -X * hz
    dsimp only [P, N, M, f]
    linear_combination f 12 * h + f 12 * ρ (𝔣 4) ^ 6 * ρ (𝔣 6) ^ 2 *
      ρ (𝔣 24) ^ 4 * hneg
  have he : f 12 * f 2 * N = (f 2 * f 6 * f 8 * f 2) * P := by
    dsimp only [P, N]
    ring_nf
    simp only [← h4, ← h12, hs 6 (by decide)]
    ring
  have ho : f 12 * f 2 * M = (f 6 ^ 3 * f 24) * P := by
    dsimp only [P, M]
    ring_nf
    rw [show f 6 ^ 4 = (f 6 ^ 2) ^ 2 by ring, hs 6 (by decide)]
    simp only [← h4, ← h12]
    ring
  have hP : IsUnit P := by
    dsimp only [P]
    exact (((((hu 2 (by decide)).mul ((hu 4 (by decide)).pow 2)).mul
      (hu 6 (by decide))).mul ((hu 8 (by decide)).pow 2)).mul
      ((hu 12 (by decide)).pow 2)).mul ((hu 24 (by decide)).pow 2)
  have hclear : B * f 2 = f 2 * f 6 * f 8 * f 2 + X * (f 6 ^ 3 * f 24) := by
    apply hP.mul_right_cancel
    calc
      B * f 2 * P = f 2 * (B * P) := by ring
      _ = f 12 * f 2 * N + X * (f 12 * f 2 * M) := by rw [hQ]; ring
      _ = _ := by rw [he, ho]; ring
  apply (hu 2 (by decide)).mul_right_cancel
  simp only [← map_expand, auxiliarySeries, map_mul, map_pow,
    expand_qEulerProduct 2 3 (by decide) (by decide),
    expand_qEulerProduct 2 12 (by decide) (by decide),
    expand_inverseEuler 2 1 (by decide) (by decide)]
  have hi := congrArg ρ (inverseEuler_mul 2 (by decide))
  simp only [map_mul, map_one] at hi
  dsimp only [B, f] at hclear ⊢
  linear_combination hclear - X * ρ (𝔣 6) ^ 3 * ρ (𝔣 24) * hi

private lemma oddSeries_coeff_two (n r : ℕ) (hr : r = 2 ∨ r = 3) :
    (2 : ℤ) ∣ coeff (8 * n + 2 * r + 1) oddSeries := by
  let ρ := map (Int.castRingHom (ZMod 2))
  have hE : 𝔣 16 * 𝔣 12 * inverseEuler 8 =
      expand 4 (by decide) (𝔣 4 * 𝔣 3 * inverseEuler 2) := by
    simp only [map_mul, expand_qEulerProduct 4 4 (by decide) (by decide),
      expand_qEulerProduct 4 3 (by decide) (by decide),
      expand_inverseEuler 4 2 (by decide) (by decide)]
  have hO : 𝔣 4 * 𝔣 24 ^ 2 * inverseEuler 8 =
      expand 4 (by decide) (𝔣 1 * 𝔣 6 ^ 2 * inverseEuler 2) := by
    simp only [map_mul, map_pow, expand_qEulerProduct 4 1 (by decide) (by decide),
      expand_qEulerProduct 4 6 (by decide) (by decide),
      expand_inverseEuler 4 2 (by decide) (by decide)]
  have hnot : ¬ 4 ∣ 4 * n + r := by rcases hr with rfl | rfl <;> omega
  have hprev : ¬ 4 ∣ 4 * n + r - 1 := by rcases hr with rfl | rfl <;> omega
  have hpos : 0 < 4 * n + r := by rcases hr with rfl | rfl <;> omega
  have hH : coeff (4 * n + r) (ρ auxiliarySeries) = 0 := by
    rw [auxiliarySeries_mod_two, hE, hO, map_expand, map_expand, map_add,
      coeff_expand_of_not_dvd _ _ _ hnot, zero_add,
      show 4 * n + r = (4 * n + r - 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ hprev]
  have hEven : 𝔣 2 * 𝔣 6 * 𝔣 8 = expand 2 (by decide) (𝔣 1 * 𝔣 3 * 𝔣 4) := by
    simp only [map_mul, expand_qEulerProduct 2 1 (by decide) (by decide),
      expand_qEulerProduct 2 3 (by decide) (by decide),
      expand_qEulerProduct 2 4 (by decide) (by decide)]
  have hcoeff : coeff (8 * n + 2 * r + 1) (ρ oddSeries) = 0 := by
    rw [oddSeries_mod_two, hEven, map_expand, map_add,
      coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 8 * n + 2 * r + 1), zero_add,
      show 8 * n + 2 * r + 1 = 2 * (4 * n + r) + 1 by omega,
      coeff_succ_X_mul, coeff_expand_mul, hH]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  dsimp only [ρ] at hcoeff
  simpa only [coeff_map, Int.coe_castRingHom] using hcoeff

private lemma twelve_branch (n r : ℕ) (hr : r = 2 ∨ r = 3) :
    (12 : ℤ) ∣ regularCubicOverlinedCount 3 (16 * n + 4 * r + 3) := by
  have hthree := oddSeries_coeff_three (8 * n + 2 * r + 1)
    (by rcases hr with rfl | rfl <;> omega)
  have htwo := oddSeries_coeff_two n r hr
  have hc : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hsix : (6 : ℤ) ∣ coeff (8 * n + 2 * r + 1) oddSeries := hc.mul_dvd hthree htwo
  obtain ⟨k, hk⟩ := hsix
  rw [show 16 * n + 4 * r + 3 = 2 * (8 * n + 2 * r + 1) + 1 by omega, odd_coefficient, hk]
  exact ⟨k, by ring⟩

@[expose] public section

/-- **Congruences modulo 18 and 12 for 3-regular cubic partitions with odd parts overlined.**
Let $a_3(n)$ be the number of $3$-regular cubic partitions of $n$ with odd parts overlined.
For every $n \ge 0$, $a_3(8n + 5)$ is divisible by $18$, and $a_3(16n + 11)$ and
$a_3(16n + 15)$ are divisible by $12$.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Corollary 1,
eqs. (39)–(41) (`integers-2024-A101-cor-1`). -/
public theorem regularCubicOverlinedCount_three_mod_eighteen_twelve (n : ℕ) :
    (18 : ℤ) ∣ regularCubicOverlinedCount 3 (8 * n + 5) ∧
      (12 : ℤ) ∣ regularCubicOverlinedCount 3 (16 * n + 11) ∧
      (12 : ℤ) ∣ regularCubicOverlinedCount 3 (16 * n + 15) := by
  refine ⟨?_, twelve_branch n 2 (Or.inl rfl), twelve_branch n 3 (Or.inr rfl)⟩
  obtain ⟨k, hk⟩ := oddSeries_coeff_nine n
  rw [show 8 * n + 5 = 2 * (4 * n + 2) + 1 by omega, odd_coefficient, hk]
  exact ⟨k, by ring⟩

end

end MetaMathlibExt
