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

open arndtCompositionCount_eq_positive_sum renaming partsSeries → lengthSeries,
  partsSeries_zero → lengthSeries_zero, partsSeries_add_two → lengthSeries_add_two

section Helpers

open PowerSeries
open arndtCompositionCount_eq_positive_sum (pairSeries pairDenom pairSeries_mul_denom)
open arndtCompositionCount_isEquivalent (count_one)

private lemma lengthSeries_one_mul : lengthSeries 1 * (1 - X) = (X : PowerSeries ℤ) := by
  ext n
  rcases n with _ | _ | n <;>
    simp [lengthSeries, mul_sub, coeff_succ_mul_X, coeff_X, count_one]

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
    (1 - X ^ 2) * euler pairSeries = (C 3 + C 1 * X) * pairSeries := by
  apply differential_of_fraction pairSeries_mul_denom
  · intro h
    have hc := congrArg (constantCoeff (R := ℤ)) h
    simp [pairDenom] at hc
  · simp [euler, smul_eq_mul]
    ring
  · simp [pairDenom, euler, derivative.leibniz, smul_eq_mul, map_sub]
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
      rw [hp, hq, lengthSeries_add_two, euler_mul, mul_add, ← mul_assoc _ (euler pairSeries),
        mul_left_comm _ pairSeries, differential_two, ih k (by omega)]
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
