/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# A congruence modulo eight for odd designated-summand partitions

The exact two-dissection gives the generating function on the progression `4n + 2`.
Euler-product congruences and the reciprocal two-dissection identify its odd subseries
modulo eight. The resulting series on `8n + 6` has only even exponents, proving that
`PD₂(16n + 14)` is divisible by eight for every natural number `n`.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 10.
-/

open PowerSeries

namespace MetaMathlibExt

private abbrev S := (ZMod 8)⟦X⟧

private noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 8))

private noncomputable abbrev F (k : ℕ) : S := red (qEulerProduct k)

local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)

private theorem constantCoeff_F (k : ℕ) (hk : 0 < k) : constantCoeff (F k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, map_one]

private theorem unit_F (k : ℕ) (hk : 0 < k) : IsUnit (F k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_F k hk]
  exact isUnit_one

private theorem expand_F (k : ℕ) (hk : k ≠ 0) : σ (F k) = F (2 * k) := by
  rw [← map_expand, expand_qEulerProduct 2 k two_ne_zero hk]

private theorem coeff_even (U V : S) (n : ℕ) :
    coeff (2 * n) (σ U + X * σ V) = coeff n U := by
  rw [map_add, coeff_expand_mul]
  cases n with
  | zero => rw [Nat.mul_zero, coeff_zero_X_mul, add_zero]
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

private theorem coeff_odd (U V : S) (n : ℕ) :
    coeff (2 * n + 1) (σ U + X * σ V) = coeff n V := by
  rw [map_add, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add, coeff_succ_X_mul,
    coeff_expand_mul]

private theorem split_series (U : S) :
    U = σ (PowerSeries.mk (fun n => coeff (2 * n) U)) +
      X * σ (PowerSeries.mk (fun n => coeff (2 * n + 1) U)) := by
  ext n
  by_cases hn : n % 2 = 0
  · rw [show n = 2 * (n / 2) by omega, coeff_even, coeff_mk]
  · rw [show n = 2 * (n / 2) + 1 by omega, coeff_odd, coeff_mk]

private theorem extract_odd (D U A B : S) (h : σ D * U = σ A + X * σ B) :
    D * PowerSeries.mk (fun n => coeff (2 * n + 1) U) = B := by
  have hp : σ (D * PowerSeries.mk (fun n => coeff (2 * n) U)) +
      X * σ (D * PowerSeries.mk (fun n => coeff (2 * n + 1) U)) = σ A + X * σ B := by
    calc
      _ = σ D * U := by
        conv_rhs => rw [split_series U]
        simp only [map_mul]
        ring
      _ = _ := h
  ext n
  simpa only [coeff_odd] using congrArg (coeff (2 * n + 1)) hp

/-- If `c * m = 8` and every coefficient of `A` is congruent to the corresponding coefficient of
`B` modulo `m`, then `c * red A = c * red B` in `(ZMod 8)⟦X⟧`. -/
private theorem natCast_mul_red_eq_of_modEq (c : ℕ) {m : ℤ} {A B : ℤ⟦X⟧} (hcm : c * m = 8)
    (h : ∀ n, coeff n A ≡ coeff n B [ZMOD m]) : (c : S) * red A = c * red B := by
  ext n
  have hn := (h n).mul_left' (c := c)
  rw [hcm] at hn
  simpa [coeff_map] using (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hn

private theorem twice_fourth_power (k : ℕ) (hk : 0 < k) :
    2 * F k ^ 4 = 2 * F (2 * k) ^ 2 := by
  simpa [mul_comm k] using natCast_mul_red_eq_of_modEq 2 (by norm_num)
    (qEulerProduct_iterated_primePower_congruence 2 2 k 1 1
      Nat.prime_two hk (by decide) (by decide) (by decide))

private theorem four_times_square (k : ℕ) (hk : 0 < k) :
    4 * F k ^ 2 = 4 * F (2 * k) := by
  simpa [mul_comm k] using natCast_mul_red_eq_of_modEq 4 (by norm_num)
    (qEulerProduct_iterated_primePower_congruence 2 1 k 1 1
      Nat.prime_two hk (by decide) (by decide) (by decide))

private theorem series_eight_mul_add_six :
    red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (8 * n + 6))) =
      4 * F 2 ^ 3 * F 6 ^ 2 := by
  let G := red (PowerSeries.mk oddDesignatedSummandsCount)
  let E := red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n)))
  let O := red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1)))
  let R := red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (4 * n + 2)))
  let T := red (PowerSeries.mk (fun n => oddDesignatedSummandsCount (8 * n + 6)))
  have hg := congrArg red oddDesignatedSummandsCount_generatingFunction
  have he := congrArg red oddDesignatedSummandsCount_two_dissection.1
  have ho := congrArg red oddDesignatedSummandsCount_two_dissection.2
  simp only [map_mul, map_pow] at hg he ho
  have hsplit : G = σ E + X * σ O := by
    convert split_series G using 4 <;> ext n <;> simp [G, E, O, coeff_map]
  have hE : E = G ^ 2 := by
    apply (((unit_F 1 (by decide)).pow 2).mul ((unit_F 3 (by decide)).pow 2) |>.mul
      ((unit_F 12 (by decide)).pow 2)).mul_left_cancel
    have hh := congrArg (fun U : S => U ^ 2) hg
    simp only [mul_pow] at hh
    linear_combination he - hh
  have hsq : G ^ 2 = σ (E ^ 2 + X * O ^ 2) + X * σ (2 * E * O) := by
    rw [hsplit]
    simp only [map_add, map_mul, map_pow, expand_X, map_ofNat]
    ring
  have hR : R = 2 * E * O := by
    ext n
    have h := congrArg (coeff (2 * n + 1)) (hE.trans hsq)
    simpa only [E, R, coeff_map, coeff_mk, coeff_odd,
      show 2 * (2 * n + 1) = 4 * n + 2 by omega] using h
  have hRexact : F 1 ^ 6 * F 3 ^ 2 * R = 2 * F 2 ^ 6 * F 6 ^ 2 := by
    apply (((unit_F 4 (by decide)).pow 2).mul ((unit_F 6 (by decide)).pow 2) |>.mul
      ((unit_F 12 (by decide)).pow 2)).mul_right_cancel
    rw [hR]
    linear_combination 2 * (F 2 ^ 6 * F 12 ^ 2) * he +
      2 * (F 1 ^ 2 * F 3 ^ 2 * F 12 ^ 2 * E) * ho
  have hRreduced : F 1 ^ 2 * F 3 ^ 2 * R = 2 * F 2 ^ 4 * F 6 ^ 2 := by
    apply ((unit_F 2 (by decide)).pow 2).mul_right_cancel
    rw [hR] at hRexact ⊢
    linear_combination hRexact -
      (F 1 ^ 2 * F 3 ^ 2 * E * O) * twice_fourth_power 1 (by decide)
  let L := F 2 ^ 4 * F 4 * F 6 ^ 4 * F 8 ^ 2 * F 12 * F 24 ^ 2
  let A := F 2 ^ 2 * F 8 ^ 4 * F 12 ^ 6
  let B := F 4 ^ 6 * F 6 ^ 2 * F 24 ^ 4
  have hr := congrArg red one_div_f1_f3_two_dissection
  simp only [map_mul, map_pow, map_add, map_X] at hr
  have hrecip : L = F 1 * F 3 * (A + X * B) := by
    dsimp only [L, A, B]
    linear_combination hr
  have hscaled : L ^ 2 * R = 2 * F 2 ^ 4 * F 6 ^ 2 * (A + X * B) ^ 2 := by
    rw [hrecip]
    linear_combination (A + X * B) ^ 2 * hRreduced
  let D := F 1 ^ 8 * F 2 ^ 2 * F 3 ^ 8 * F 4 ^ 4 * F 6 ^ 2 * F 12 ^ 4
  let P := 2 * F 1 ^ 4 * F 3 ^ 2 *
    (F 1 ^ 4 * F 4 ^ 8 * F 6 ^ 12 + X * F 2 ^ 12 * F 3 ^ 4 * F 12 ^ 8)
  let Q := 4 * F 1 ^ 6 * F 2 ^ 6 * F 3 ^ 4 * F 4 ^ 4 * F 6 ^ 6 * F 12 ^ 4
  have hparts : σ D * R = σ P + X * σ Q := by
    dsimp only [D, P, Q]
    simp (disch := decide) only [map_mul, map_pow, map_add, map_ofNat, expand_X,
      expand_F, Nat.reduceMul]
    dsimp only [L, A, B] at hscaled
    linear_combination hscaled
  have hT : F 1 ^ 2 * F 3 ^ 4 * T = 4 * F 2 ^ 4 * F 6 ^ 4 := by
    have hh := extract_odd D R P Q hparts
    have hcoeff : PowerSeries.mk (fun n => coeff (2 * n + 1) R) = T := by
      ext n
      simp only [R, T, coeff_mk, coeff_map,
        show 4 * (2 * n + 1) + 2 = 8 * n + 6 by omega]
    rw [hcoeff] at hh
    have hc : IsUnit (F 1 ^ 6 * F 2 ^ 2 * F 3 ^ 4 * F 4 ^ 4 * F 6 ^ 2 * F 12 ^ 4) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp (disch := decide) [constantCoeff_F]
    apply hc.mul_left_cancel
    dsimp only [D, Q] at hh
    linear_combination hh
  have hfour : ∃ V : S, T = 4 * V := by
    let J := invOfUnit (F 1 ^ 2 * F 3 ^ 4) 1
    have hc : constantCoeff (F 1 ^ 2 * F 3 ^ 4) = ((1 : (ZMod 8)ˣ) : ZMod 8) := by
      simp [constantCoeff_F 1 (by decide), constantCoeff_F 3 (by decide)]
    have hj : (F 1 ^ 2 * F 3 ^ 4) * J = 1 := mul_invOfUnit _ _ hc
    refine ⟨J * F 2 ^ 4 * F 6 ^ 4, ?_⟩
    apply (((unit_F 1 (by decide)).pow 2).mul ((unit_F 3 (by decide)).pow 4)).mul_left_cancel
    linear_combination hT - (4 * F 2 ^ 4 * F 6 ^ 4) * hj
  obtain ⟨V, hV⟩ := hfour
  have hTred : F 2 * F 6 ^ 2 * T = 4 * F 2 ^ 4 * F 6 ^ 4 := by
    rw [hV] at hT ⊢
    have h₁ := four_times_square 1 (by decide)
    have h₃ := twice_fourth_power 3 (by decide)
    linear_combination hT - (F 3 ^ 4 * V) * h₁ - (2 * F 2 * V) * h₃
  change T = 4 * F 2 ^ 3 * F 6 ^ 2
  apply ((unit_F 2 (by decide)).mul ((unit_F 6 (by decide)).pow 2)).mul_left_cancel
  linear_combination hTred

/-- **$\mathrm{PD}_2(16n + 14)$ is divisible by 8.** Write $\mathrm{PD}_2(m)$ for the number of
partitions of $m$ with designated summands in which every part is odd. For every natural number $n$,
$\mathrm{PD}_2(16n + 14) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 10
(`integers-2024-A16-thm-10`). -/
public theorem oddDesignatedSummandsCount_sixteen_mul_add_fourteen (n : ℕ) :
    oddDesignatedSummandsCount (16 * n + 14) ≡ 0 [ZMOD 8] := by
  have hEven : 4 * F 2 ^ 3 * F 6 ^ 2 = σ (4 * F 1 ^ 3 * F 3 ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat, expand_F 1 one_ne_zero,
      expand_F 3 (by decide), Nat.reduceMul]
  have h := congrArg (coeff (2 * n + 1)) (series_eight_mul_add_six.trans hEven)
  rw [coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 2 * n + 1)] at h
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  simpa only [coeff_map, Int.coe_castRingHom, coeff_mk,
    show 8 * (2 * n + 1) + 6 = 16 * n + 14 by omega,
    Int.cast_zero] using h

end MetaMathlibExt
