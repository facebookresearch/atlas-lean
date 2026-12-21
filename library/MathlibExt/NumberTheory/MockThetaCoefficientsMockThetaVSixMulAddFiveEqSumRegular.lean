/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.GeneralizedCubicPartitionCongruences
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection

/-!
# The coefficients of degree `6n+5` in the eighth-order mock theta function `v`

The three-dissection of `1 / (f₁ f₂)` supplies the residue `2` part of `f₄³ / (f₁ f₂)`:
after splitting `f₄³ f₉³`, the other term contains `f₁² / f₂`, which has no such part.
The remaining factor `f₄` gives the two pentagonal sums.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct
local notation "E" => expand 3 (by decide : 3 ≠ 0)

namespace mockThetaV_six_mul_add_five_eq_sum_regular

-- Clear a common denominator in X³. The first two summands on the right collect
-- the degrees 0 and 1 modulo 3, leaving a single product in the third class.
private lemma cleared_dissection (F : ℤ⟦X⟧) (hF : 𝔣 1 * 𝔣 2 * F = 𝔣 4 ^ 3) :
    ∃ A B : ℤ⟦X⟧,
      E (𝔣 1 ^ 6 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 * 𝔣 6 ^ 3) * F =
        E A + X * E B + 3 * X ^ 2 * E (𝔣 1 ^ 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 4) := by
  let P := 𝔣 1 * 𝔣 2 ^ 4 * 𝔣 4
  let Q := 𝔣 12 ^ 3 * 𝔣 1 ^ 6 * 𝔣 2 ^ 5 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2
  refine ⟨P * (𝔣 2 ^ 4 * 𝔣 3 ^ 12 - 2 * X * 𝔣 1 ^ 3 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9) +
      X * Q * 𝔣 2 * 𝔣 3 ^ 3,
    P * (𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9 * 𝔣 6 ^ 3 + 4 * X * 𝔣 1 ^ 4 * 𝔣 6 ^ 12) -
      2 * X * Q * 𝔣 1 * 𝔣 6 ^ 3, ?_⟩
  have hne : 𝔣 1 * 𝔣 2 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    rw [map_mul, constantCoeff_qEulerProduct le_rfl, constantCoeff_qEulerProduct (by decide),
      map_zero, one_mul] at hc
    exact one_ne_zero hc
  apply mul_left_cancel₀ hne
  simp only [P, Q, map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X,
    expand_qEulerProduct 3 1 (by decide) one_ne_zero,
    expand_qEulerProduct 3 2 (by decide) two_ne_zero,
    expand_qEulerProduct 3 3 (by decide) (by decide),
    expand_qEulerProduct 3 4 (by decide) (by decide),
    expand_qEulerProduct 3 6 (by decide) (by decide),
    expand_qEulerProduct 3 12 (by decide) (by decide),
    show 3 * 1 = 3 by rfl, show 3 * 2 = 6 by rfl, show 3 * 3 = 9 by rfl,
    show 3 * 4 = 12 by rfl, show 3 * 6 = 18 by rfl, show 3 * 12 = 36 by rfl]
  linear_combination
    𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3 * hF +
    𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 *
      generalizedCubicPartitionCongruences.qEulerProduct_three_six_twelve +
    𝔣 3 * 𝔣 6 ^ 4 * 𝔣 12 * one_div_f1_f2_dissection +
    X ^ 3 * 𝔣 36 ^ 3 * 𝔣 1 * 𝔣 3 ^ 6 * 𝔣 6 ^ 5 * 𝔣 9 ^ 2 * 𝔣 18 ^ 2 *
      qEulerProduct_sq_div_three_dissection

private lemma coeff_three_mul_add_two (F : ℤ⟦X⟧) (hF : 𝔣 1 * 𝔣 2 * F = 𝔣 4 ^ 3) (n : ℕ) :
    coeff (3 * n + 2) F = 3 * coeff n (𝔣 4 * (𝔣 6 * invOfUnit (𝔣 1) 1) ^ 3) := by
  obtain ⟨A, B, h⟩ := cleared_dissection F hF
  let D := 𝔣 1 ^ 6 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 * 𝔣 6 ^ 3
  let T := 𝔣 4 * (𝔣 6 * invOfUnit (𝔣 1) 1) ^ 3
  have hD : D * invOfUnit D 1 = 1 := by
    apply mul_invOfUnit
    simp only [D, map_mul, map_pow, constantCoeff_qEulerProduct le_rfl,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 6), one_pow, one_mul, Units.val_one]
  have hm : 𝔣 1 ^ 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 4 = D * T := by
    have hi := mul_invOfUnit (𝔣 1) 1 (constantCoeff_qEulerProduct le_rfl)
    calc
      _ = 𝔣 1 ^ 3 * 𝔣 2 ^ 6 * 𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 4 * (𝔣 1 * invOfUnit (𝔣 1) 1) ^ 3 := by
        rw [hi, one_pow, mul_one]
      _ = _ := by unfold T D; ring
  rw [hm] at h
  have hsplit : F = E (A * invOfUnit D 1) + X * E (B * invOfUnit D 1) +
      3 * (X ^ 2 * E T) := by
    have hu : E D * E (invOfUnit D 1) = 1 := by rw [← map_mul, hD, map_one]
    rw [map_mul (E) D T] at h
    rw [map_mul, map_mul]
    linear_combination E (invOfUnit D 1) * h - (F - 3 * X ^ 2 * E T) * hu
  rw [hsplit, map_add, map_add, coeff_expand_of_not_dvd _ _ _ (by omega), coeff_succ_X_mul,
    coeff_expand_of_not_dvd _ _ _ (by omega), coeff_ofNat_mul, coeff_X_pow_mul',
    ite_eq_left (by omega), Nat.add_sub_cancel, coeff_expand_mul, zero_add, zero_add]

private lemma split_interval (f : ℤ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k = f 0 + (∑ m ∈ Finset.Icc 1 n, f m) +
      ∑ m ∈ Finset.Icc 1 n, f (-(m : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints, ih,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    ring

private lemma coeff_four_mul (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (𝔣 4 * F) = coeff n F +
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m => 2 * m * (3 * m + 1) ≤ n),
        (-1) ^ m * coeff (n - 2 * m * (3 * m + 1)) F) +
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m => 2 * m * (3 * m - 1) ≤ n),
        (-1) ^ m * coeff (n - 2 * m * (3 * m - 1)) F := by
  rw [qEulerProduct_eq_expand 4 (by decide),
    overpartitionOdd_square_recurrence.coeff_expanded_pentagonal_mul,
    Finset.sum_filter, split_interval, Finset.sum_filter, Finset.sum_filter]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [pentagonal_def]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have he : 4 * pentagonal (-(m : ℤ)) = 2 * m * (3 * m + 1) := by
      zify
      linear_combination 2 * two_mul_natCast_pentagonal_neg (m : ℤ)
    simp only [he, Int.natAbs_natCast]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := (Finset.mem_Icc.mp hm).1
    have he : 4 * pentagonal (m : ℤ) = 2 * m * (3 * m - 1) := by
      zify [show 1 ≤ 3 * m by omega]
      linear_combination 2 * two_mul_natCast_pentagonal (m : ℤ)
    simp only [neg_neg, he, Int.natAbs_neg, Int.natAbs_natCast]

end mockThetaV_six_mul_add_five_eq_sum_regular

open mockThetaV_six_mul_add_five_eq_sum_regular

/-- **Sum formula for the coefficients of $q^{6n+5}$ in $v(q)$.** Let $P_v(n)$ be the
coefficient of $q^n$ in the eighth-order mock theta function $v(q)$, for $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, and let $b_6^3(k)$ be the coefficient of $q^k$ in the
integer power series $(f_6 / f_1)^3$. Then for every $n \ge 0$,
$P_v(6n+5) = 3 b_6^3(n) + 3 \sum_{m \ge 1,\ 2m(3m+1) \le n} (-1)^m b_6^3\bigl(n - 2m(3m+1)\bigr) +
3 \sum_{m \ge 1,\ 2m(3m-1) \le n} (-1)^m b_6^3\bigl(n - 2m(3m-1)\bigr)$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 4
(`integers-2025-A72-thm-4`) (not read; unverified). -/
public theorem mockThetaV_six_mul_add_five_eq_sum_regular (n : ℕ) :
    coeff (6 * n + 5) mockThetaV =
      3 * coeff n ((𝔣 6 * invOfUnit (𝔣 1) 1) ^ 3) +
        3 * ∑ m ∈ (Finset.Icc 1 n).filter (fun m => 2 * m * (3 * m + 1) ≤ n),
          (-1) ^ m * coeff (n - 2 * m * (3 * m + 1)) ((𝔣 6 * invOfUnit (𝔣 1) 1) ^ 3) +
        3 * ∑ m ∈ (Finset.Icc 1 n).filter (fun m => 2 * m * (3 * m - 1) ≤ n),
          (-1) ^ m * coeff (n - 2 * m * (3 * m - 1)) ((𝔣 6 * invOfUnit (𝔣 1) 1) ^ 3) := by
  let F := 𝔣 4 ^ 3 * invOfUnit (𝔣 1 * 𝔣 2) 1
  have hF : 𝔣 1 * 𝔣 2 * F = 𝔣 4 ^ 3 := by
    have hc : constantCoeff (𝔣 1 * 𝔣 2) = ((1 : ℤˣ) : ℤ) := by
      rw [map_mul, constantCoeff_qEulerProduct le_rfl, constantCoeff_qEulerProduct (by decide),
        one_mul, Units.val_one]
    unfold F
    rw [mul_left_comm, mul_invOfUnit _ _ hc, mul_one]
  rw [mockThetaV_coeff_six_mul_add_five_mod_three.coeff_six_mul_add_five_of_euler_product F hF,
    coeff_three_mul_add_two F hF, coeff_four_mul, mul_add, mul_add]

end MetaMathlibExt
