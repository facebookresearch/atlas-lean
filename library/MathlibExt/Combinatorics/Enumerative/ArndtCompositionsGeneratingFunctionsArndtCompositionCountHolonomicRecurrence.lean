/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.AntiPalindromicGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions
public import MathlibExt.Combinatorics.Enumerative.ArndtLastPartBounds
public import MathlibExt.Combinatorics.Enumerative.ArndtLastPartGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.ArndtPositiveSum
public import MathlibExt.Combinatorics.Enumerative.ArndtReducedAntiPalindromic
public import MathlibExt.Combinatorics.Enumerative.BlockArndtGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.KArndtTotalGFNeg
public import MathlibExt.Combinatorics.Enumerative.KArndtTotalGFNonneg
public import MathlibExt.Combinatorics.Enumerative.ReducedAntiPalindromicGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsArndtCompositionExpectedPartsIsEquivalent
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Holonomic recurrence for Arndt compositions

This module proves `arndtCompositionCount_holonomic_recurrence`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open PowerSeries

private noncomputable def lengthSeries (m : ℕ) : PowerSeries ℤ :=
  mk fun n ↦ (arndtCompositionCount (fun _ => True) n m : ℤ)

private lemma lengthSeries_zero : lengthSeries 0 = 1 := by
  ext n
  cases n <;> simp [lengthSeries, arndtCompositionCount, coeff_one]

private lemma lengthSeries_one_mul : lengthSeries 1 * (1 - X) = X := by
  have h (n : ℕ) :
      arndtCompositionCount (fun _ => True) n 1 = if n = 0 then 0 else 1 := by
    cases n <;> simp [arndtCompositionCount, Finset.Nat.antidiagonalTuple_one, Fin.forall_fin_one,
      Finset.filter_singleton]
  ext n
  rcases n with _ | _ | n <;>
    simp [lengthSeries, mul_sub, coeff_succ_mul_X, coeff_X, h]

private lemma lengthSeries_two_mul :
    lengthSeries 2 * ((1 - X) * (1 - X ^ 2)) = X ^ 3 := by
  have hexpand : lengthSeries 2 * ((1 - X) * (1 - X ^ 2)) =
      lengthSeries 2 - X * lengthSeries 2 - X ^ 2 * lengthSeries 2 +
        X ^ 3 * lengthSeries 2 := by ring
  rw [hexpand]
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_X_pow, lengthSeries, coeff_mk,
    arndtCompositionCount_univ_two]
  rcases n with _ | _ | _ | n
  · norm_num
  · norm_num [coeff_succ_X_mul, coeff_mk, arndtCompositionCount_univ_two]
  · norm_num [coeff_succ_X_mul, coeff_mk, arndtCompositionCount_univ_two]
  · rw [coeff_succ_X_mul]
    simp only [coeff_mk]
    split_ifs <;> omega

private lemma lengthSeries_add_two (m : ℕ) :
    lengthSeries (m + 2) = lengthSeries 2 * lengthSeries m := by
  ext n
  simpa only [lengthSeries, coeff_mk, coeff_mul, arndtCompositionCount_univ_two, Nat.cast_sum,
    Nat.cast_mul] using
      congrArg (fun a : ℕ ↦ (a : ℤ)) (arndtCompositionCount_add_two n m)

-- The Euler operator multiplies the coefficient at weight `n` by `n`.
private noncomputable def euler (F : PowerSeries ℤ) : PowerSeries ℤ :=
  X * derivative F

private lemma euler_mul (F G : PowerSeries ℤ) :
    euler (F * G) = euler F * G + F * euler G := by
  simp only [euler, derivative.leibniz, smul_eq_mul]
  ring

-- Differentiate the denominator-cleared identity and cancel the denominator.
private lemma differential_of_fraction {F D N : PowerSeries ℤ} {p q : ℤ}
    (h : F * D = N) (hD : D ≠ 0) (hN : euler N = C p * N)
    (hd : (1 - X ^ 2) * euler D = -(C q * X + C p * X ^ 2) * D) :
    (1 - X ^ 2) * euler F = (C p + C q * X) * F := by
  apply mul_right_cancel₀ hD
  calc
    _ = (1 - X ^ 2) * euler (F * D) - F * ((1 - X ^ 2) * euler D) := by
      rw [euler_mul]
      ring
    _ = _ := by
      rw [h, hN, hd, ← h]
      ring

private lemma differential_one :
    (1 - X ^ 2) * euler (lengthSeries 1) = (C 1 + C 1 * X) * lengthSeries 1 := by
  apply differential_of_fraction lengthSeries_one_mul
  · intro h
    have hc := congrArg (constantCoeff (R := ℤ)) h
    simp at hc
  · simp [euler]
  · simp [euler, map_sub, derivative_X]
    ring

private lemma differential_two :
    (1 - X ^ 2) * euler (lengthSeries 2) = (C 3 + C 1 * X) * lengthSeries 2 := by
  apply differential_of_fraction lengthSeries_two_mul
  · intro h
    have hc := congrArg (constantCoeff (R := ℤ)) h
    simp at hc
  · simp [euler, smul_eq_mul]
    ring
  · simp [euler, derivative.leibniz, smul_eq_mul, map_sub]
    ring

private lemma lengthSeries_differential (m : ℕ) :
    (1 - X ^ 2) * euler (lengthSeries m) =
      (C ((m : ℤ) + (m / 2 : ℕ)) + C ((m : ℤ) - (m / 2 : ℕ)) * X) * lengthSeries m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [lengthSeries_zero, euler]
    | 1 => simpa using differential_one
    | k + 2 =>
      have hp : ((k + 2 : ℕ) : ℤ) + ((k + 2) / 2 : ℕ) = ((k : ℤ) + (k / 2 : ℕ)) + 3 := by
        omega
      have hq : ((k + 2 : ℕ) : ℤ) - ((k + 2) / 2 : ℕ) = ((k : ℤ) - (k / 2 : ℕ)) + 1 := by
        omega
      rw [hp, hq, lengthSeries_add_two, euler_mul, mul_add, ← mul_assoc _ (euler (lengthSeries 2)),
        mul_left_comm _ (lengthSeries 2), differential_two, ih k (by omega)]
      simp only [map_add]
      ring

private lemma coeff_euler (F : PowerSeries ℤ) (n : ℕ) :
    coeff n (euler F) = (n : ℤ) * coeff n F := by
  cases n with
  | zero => simp [euler, coeff_zero_X_mul]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

end Helpers

/-- **Holonomic recurrence for Arndt compositions.** Let $a(n, m)$ be the number of Arndt
compositions of $n$ with $m$ parts. For all $n, m \ge 0$,
$$(m - n - 2 + \lfloor m/2 \rfloor)\, a(n+2, m) + (m - \lfloor m/2 \rfloor)\, a(n+1, m) +
n\, a(n, m) = 0.$$

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 4 (`integers-2024-A35-thm-4`). -/
public theorem arndtCompositionCount_holonomic_recurrence (n m : ℕ) :
    ((m : ℤ) - n - 2 + (m / 2 : ℕ)) * arndtCompositionCount (fun _ => True) (n + 2) m +
        ((m : ℤ) - (m / 2 : ℕ)) * arndtCompositionCount (fun _ => True) (n + 1) m +
          (n : ℤ) * arndtCompositionCount (fun _ => True) n m = 0
    := by
  open PowerSeries in
  have h := congrArg (coeff (R := ℤ) (n + 2)) (lengthSeries_differential m)
  simp only [sub_mul, one_mul, add_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_succ_X_mul, show 2 ≤ n + 2 by omega, ite_true, Nat.add_sub_cancel,
    coeff_euler, lengthSeries, coeff_mk, Nat.cast_add, Nat.cast_ofNat] at h
  linear_combination -h

end

end MetaMathlibExt
