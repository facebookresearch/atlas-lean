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

import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Alternating sum and recurrence for Arndt compositions

* `MetaMathlibExt.arndtCompositionCount_eq_alternating_sum_and_recurrence`
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset PowerSeries

/-- The weight generating function for Arndt compositions with exactly `m` parts. -/
private noncomputable def countSeries (m : ℕ) : PowerSeries ℤ :=
  mk fun n ↦ (arndtCompositionCount (fun _ => True) n m : ℤ)

/-- The weight generating function for one descending pair of positive parts. -/
private noncomputable def pairSeries : PowerSeries ℤ :=
  mk fun n ↦ (((n - 1) / 2 : ℕ) : ℤ)

/-- The inverse of `1 + X`. -/
private noncomputable def altSeries : PowerSeries ℤ :=
  binomialSeries ℤ (-1 : ℤ)

/-- The inverse of `1 - X`. -/
private noncomputable def geomSeries : PowerSeries ℤ :=
  rescale (-1 : ℤ) altSeries

private lemma altSeries_mul : altSeries * (1 + X) = 1 := by
  have h : binomialSeries ℤ (1 : ℤ) = 1 + X := by
    simpa using (binomialSeries_nat (R := ℤ) (A := ℤ) 1)
  rw [altSeries, ← h, ← binomialSeries_add]
  norm_num

private lemma geomSeries_mul : geomSeries * (1 - X) = 1 := by
  simpa only [geomSeries, map_mul, map_add, map_one, rescale_neg_one_X, sub_eq_add_neg] using
    congrArg (rescale (-1 : ℤ)) altSeries_mul

private lemma coeff_altSeries_pow (m j : ℕ) :
    coeff j (altSeries ^ m) = Ring.choose ((m : ℤ) + j - 1) j * (-1) ^ j := by
  have h : altSeries ^ m = binomialSeries ℤ (-(m : ℤ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, altSeries, ← binomialSeries_add, Nat.cast_succ, neg_add_rev, add_comm]
  rw [h, binomialSeries_coeff, zsmul_eq_mul, mul_one, Int.cast_id, Ring.choose_neg,
    Units.smul_def, zsmul_eq_mul, Int.cast_id, Int.coe_negOnePow_natCast, mul_comm]

private lemma coeff_geomSeries_pow (m j : ℕ) :
    coeff j (geomSeries ^ m) = Ring.choose ((m : ℤ) + j - 1) j := by
  rw [geomSeries, ← map_pow, coeff_rescale, coeff_altSeries_pow]
  calc
    _ = Ring.choose ((m : ℤ) + j - 1) j * ((-1 : ℤ) * (-1)) ^ j := by rw [mul_pow]; ring
    _ = _ := by simp

private lemma coeff_geomSeries (j : ℕ) : coeff j geomSeries = 1 := by
  rw [← pow_one geomSeries, coeff_geomSeries_pow, Nat.cast_one,
    show (1 : ℤ) + j - 1 = (j : ℤ) by ring, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

private lemma countSeries_zero : countSeries 0 = 1 := by
  ext n
  cases n <;> simp [countSeries, arndtCompositionCount, coeff_one]

private lemma countSeries_one : countSeries 1 = X * geomSeries := by
  ext n
  rcases n with _ | n
  · simp [countSeries, arndtCompositionCount, Nat.antidiagonalTuple_one, Fin.forall_fin_one]
  · simp [countSeries, arndtCompositionCount, Nat.antidiagonalTuple_one, Fin.forall_fin_one,
      filter_singleton, coeff_succ_X_mul, coeff_geomSeries]

private lemma countSeries_add_two (m : ℕ) :
    countSeries (m + 2) = pairSeries * countSeries m := by
  ext n
  simp only [countSeries, pairSeries, coeff_mk, coeff_mul, arndtCompositionCount_add_two,
    Nat.cast_sum, Nat.cast_mul]

-- Increasing both parts by one accounts for every pair whose smaller part exceeds one.
private lemma pairSeries_mul_one_sub_sq : pairSeries * (1 - X ^ 2) = X ^ 3 * geomSeries := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow_mul']
  rcases n with _ | _ | _ | n
  · norm_num [pairSeries]
  · norm_num [pairSeries]
  · norm_num [pairSeries]
  · simp only [show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega, ↓reduceIte, pairSeries,
      coeff_mk, coeff_geomSeries]
    omega

private noncomputable abbrev pairDenom : PowerSeries ℤ := (1 - X) * (1 - X ^ 2)

private lemma pairSeries_mul_denom : pairSeries * pairDenom = X ^ 3 := by
  calc
    _ = (pairSeries * (1 - X ^ 2)) * (1 - X) := by dsimp only [pairDenom]; ac_rfl
    _ = _ := by rw [pairSeries_mul_one_sub_sq, mul_assoc, geomSeries_mul, mul_one]

private lemma pairSeries_eq : pairSeries = X ^ 3 * (geomSeries ^ 2 * altSeries) := by
  have h : pairDenom * (geomSeries ^ 2 * altSeries) = 1 := by
    calc
      _ = (geomSeries * (1 - X)) ^ 2 * (altSeries * (1 + X)) := by
        dsimp only [pairDenom]
        ring
      _ = 1 := by simp [geomSeries_mul, altSeries_mul]
  calc
    _ = pairSeries * (pairDenom * (geomSeries ^ 2 * altSeries)) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, pairSeries_mul_denom]

private lemma countSeries_eq (m : ℕ) :
    countSeries m = X ^ (m + m / 2) * (geomSeries ^ m * altSeries ^ (m / 2)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [countSeries_zero]
    | 1 => simp [countSeries_one]
    | k + 2 =>
      rw [countSeries_add_two, pairSeries_eq, ih k (by omega),
        show k + 2 + (k + 2) / 2 = k + k / 2 + 3 by omega,
        show (k + 2) / 2 = k / 2 + 1 by omega, pow_add X, pow_add geomSeries, pow_succ]
      ring

private lemma count_eq_alternating_sum (n m : ℕ) :
    (arndtCompositionCount (fun _ => True) n m : ℤ) =
      if m + m / 2 ≤ n then
        ∑ ℓ ∈ range (n - m - m / 2 + 1),
          Ring.choose ((m : ℤ) + ℓ - 1) ℓ * Ring.choose ((n : ℤ) - m - ℓ - 1) (n - m - m / 2 - ℓ) *
            (-1) ^ (n - m - m / 2 - ℓ)
      else 0 := by
  have hc : coeff n (countSeries m) = (arndtCompositionCount (fun _ => True) n m : ℤ) :=
    coeff_mk _ _
  rw [← hc]
  rw [countSeries_eq, coeff_X_pow_mul', Nat.sub_sub n m]
  split_ifs with h
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro ℓ hℓ
    have hℓ' := mem_range.mp hℓ
    rw [coeff_geomSeries_pow, coeff_altSeries_pow, mul_assoc,
      show ((m / 2 : ℕ) : ℤ) + ((n - (m + m / 2) - ℓ : ℕ) : ℤ) - 1 =
        (n : ℤ) - m - ℓ - 1 by omega]
  · rfl

private lemma count_recurrence (n m : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (arndtCompositionCount (fun _ => True) n m : ℤ) =
      arndtCompositionCount (fun _ => True) (n - 1) m +
        arndtCompositionCount (fun _ => True) (n - 2) m -
          arndtCompositionCount (fun _ => True) (n - 3) m +
            arndtCompositionCount (fun _ => True) (n - 3) (m - 2) := by
  have h : countSeries m * pairDenom = X ^ 3 * countSeries (m - 2) := by
    calc
      _ = (pairSeries * countSeries (m - 2)) * pairDenom := by
        rw [← countSeries_add_two, Nat.sub_add_cancel hm]
      _ = _ := by rw [mul_right_comm, pairSeries_mul_denom]
  have h' : countSeries m - countSeries m * X ^ 1 - countSeries m * X ^ 2 +
      countSeries m * X ^ 3 = X ^ 3 * countSeries (m - 2) := by
    rw [← h]
    dsimp only [pairDenom]
    ring
  have hc := congrArg (coeff n) h'
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_X_pow_mul', countSeries, coeff_mk,
    ite_eq_left hn, ite_eq_left (show 1 ≤ n by omega), ite_eq_left (show 2 ≤ n by omega)] at hc
  omega

end Helpers

/-- **Alternating sum and recurrence for Arndt compositions.** Let $a(n, m)$ be the number of
Arndt compositions of $n$ with $m$ parts, and write $K = n - m - \lfloor m/2 \rfloor$. For all
$n, m \ge 0$: if $m + \lfloor m/2 \rfloor \le n$, then
$$a(n, m) = \sum_{\ell=0}^{K} \binom{m+\ell-1}{\ell} \binom{n-m-\ell-1}{K-\ell} (-1)^{K-\ell},$$
and otherwise $a(n, m) = 0$. Moreover, for all $n \ge 3$ and $m \ge 2$,
$a(n, m) = a(n-1, m) + a(n-2, m) - a(n-3, m) + a(n-3, m-2)$. The binomial coefficients are the
generalized ones, $\binom{r}{k} = r(r-1)\cdots(r-k+1)/k!$ for an integer $r$, so the upper
index $-1$ is allowed and $\binom{-1}{k} = (-1)^k$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 2 (`integers-2024-A35-thm-2`). -/
public theorem arndtCompositionCount_eq_alternating_sum_and_recurrence :
    (∀ n m : ℕ, (arndtCompositionCount (fun _ => True) n m : ℤ) =
      if m + m / 2 ≤ n then
        ∑ ℓ ∈ Finset.range (n - m - m / 2 + 1),
          Ring.choose ((m : ℤ) + ℓ - 1) ℓ * Ring.choose ((n : ℤ) - m - ℓ - 1) (n - m - m / 2 - ℓ) *
            (-1) ^ (n - m - m / 2 - ℓ)
      else 0) ∧
    ∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
      (arndtCompositionCount (fun _ => True) n m : ℤ) =
        arndtCompositionCount (fun _ => True) (n - 1) m +
          arndtCompositionCount (fun _ => True) (n - 2) m -
            arndtCompositionCount (fun _ => True) (n - 3) m +
              arndtCompositionCount (fun _ => True) (n - 3) (m - 2)
    := by
  exact ⟨count_eq_alternating_sum, count_recurrence⟩

end

end MetaMathlibExt
