/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Pell–Fibonacci–tribonacci triple sum via a Pell–tribonacci convolution

This module proves `compProdSum_pell_fib_trib`: for every natural number `n`, the sum over
triples of natural numbers with sum `n` of the products `P_{k₁} F_{k₂} T_{k₃}` of a Pell, a
Fibonacci and a tribonacci number equals `P_{n+1} + F_{n+2} - T_{n+3}` minus the Pell–tribonacci
convolution `∑_{j=0}^{n} P_j T_{n-j}`.

The generating function `P` of the Pell numbers satisfies `(1 - 2X - X²) P = X`, and the
generating functions `F` and `T` of the Fibonacci and tribonacci numbers satisfy the
denominator equations `one_sub_sum_X_pow_mul_fibStepGF`. Clearing the three denominators shows
`X³ P F T = X² P + X F - T + X - X³ P T`, and the claim is the coefficient of `X^{n+3}`. A sum
over compositions is identified with a coefficient of a product of power series through
Mathlib's `PowerSeries.coeff_prod`.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci `m`-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, Corollary 23,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.tex>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

-- A composition sum is the coefficient of the product of the generating functions.
private lemma cast_compProdSum {r : ℕ} (seqs : Fin r → ℕ → ℤ) (n : ℕ) :
    ((compProdSum seqs n : ℤ) : ℚ) =
      coeff n (∏ j : Fin r, PowerSeries.mk fun k => (seqs j k : ℚ)) := by
  classical
  rw [coeff_prod, compProdSum]
  push_cast
  simp only [coeff_mk]
  refine Finset.sum_nbij' (fun k => Finsupp.equivFunOnFinite.symm fun i => (k i).val)
    (fun l i => ⟨min (l i) n, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [Finset.mem_finsuppAntidiag, hk]
  · intro l hl
    have hl' := (Finset.mem_finsuppAntidiag.mp hl).1
    have hle (i : Fin r) : l i ≤ n := hl' ▸ Finset.single_le_sum (by simp) (Finset.mem_univ i)
    simpa [Nat.min_eq_left (hle _)] using hl'
  · intro k _
    funext i
    ext
    simp [Nat.min_eq_left (Nat.lt_succ_iff.mp (k i).isLt)]
  · intro l hl
    have hl' := (Finset.mem_finsuppAntidiag.mp hl).1
    have hle (i : Fin r) : l i ≤ n := hl' ▸ Finset.single_le_sum (by simp) (Finset.mem_univ i)
    ext i
    simp [Nat.min_eq_left (hle i)]
  · intro k _
    simp

/-- The generating function of the Pell numbers. -/
private noncomputable def pellGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((MetaMathlibExt.pellNumber n : ℤ) : ℚ)

private lemma pellGF_denom : (1 - 2 * X - X ^ 2) * pellGF = X := by
  have e : (1 - 2 * X - X ^ 2) * pellGF =
      pellGF - 2 * (X * pellGF) - X * (X * pellGF) := by
    ring
  rw [e]
  ext n
  rcases n with _ | _ | n
  · simp [pellGF, MetaMathlibExt.pellNumber]
  · simp [pellGF, MetaMathlibExt.pellNumber, coeff_succ_X_mul]
  · simp only [map_sub, coeff_ofNat_mul, coeff_succ_X_mul, pellGF, coeff_mk, coeff_X]
    simp [MetaMathlibExt.pellNumber]

-- Clear the three denominators and check the resulting polynomial identity.
private lemma pell_fib_trib_GF :
    X ^ 3 * (pellGF * fibStepGF 2 * fibStepGF 3) =
      X ^ 2 * pellGF + X * fibStepGF 2 - fibStepGF 3 + X - X ^ 3 * (pellGF * fibStepGF 3) := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hD₀ (m : ℕ) : D m ≠ 0 := one_sub_sum_X_pow_ne_zero m
  have hA₀ : (1 - 2 * X - X ^ 2 : PowerSeries ℚ) ≠ 0 :=
    left_ne_zero_of_mul (pellGF_denom.trans_ne X_ne_zero)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hA₀ (hD₀ 2)) (hD₀ 3))
  calc
    _ = X ^ 3 * ((1 - 2 * X - X ^ 2) * pellGF) * (D 2 * fibStepGF 2) * (D 3 * fibStepGF 3) := by
      ring
    _ = X ^ 2 * D 2 * D 3 * ((1 - 2 * X - X ^ 2) * pellGF) +
        X * (1 - 2 * X - X ^ 2) * D 3 * (D 2 * fibStepGF 2) -
        (1 - 2 * X - X ^ 2) * D 2 * (D 3 * fibStepGF 3) +
        X * (1 - 2 * X - X ^ 2) * D 2 * D 3 -
        X ^ 3 * D 2 * ((1 - 2 * X - X ^ 2) * pellGF) * (D 3 * fibStepGF 3) := by
      simp only [hD, pellGF_denom]
      norm_num [D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Pell–Fibonacci–tribonacci triple sum via a Pell–tribonacci convolution.** Write $P_k$ for
the Pell numbers ($P_0 = 0$, $P_1 = 1$, $P_{k+2} = 2P_{k+1} + P_k$), $F_k$ and $T_k$ for the
Fibonacci $2$- and $3$-step numbers, and $\sum_{K(3,n)}$ for a sum over all
$(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = n$. For every natural number $n$,
$$
\sum_{K(3,n)} P_{k_1} F_{k_2} T_{k_3} = P_{n+1} + F_{n+2} - T_{n+3} - \sum_{j=0}^{n} P_j T_{n-j}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 23. -/
public theorem compProdSum_pell_fib_trib (n : ℕ) :
    compProdSum
        (fun i k => ![fun t => (MetaMathlibExt.pellNumber t : ℤ),
          fibStep 2, fibStep 3] i k) n =
      (MetaMathlibExt.pellNumber (n + 1) : ℤ) + fibStep 2 (n + 2) -
        fibStep 3 (n + 3) -
        ∑ j ∈ Finset.range (n + 1),
          (MetaMathlibExt.pellNumber j : ℤ) * fibStep 3 (n - j)
    := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_compProdSum, Fin.prod_univ_three]
  change coeff n (pellGF * fibStepGF 2 * fibStepGF 3) = _
  have h := congrArg (coeff (n + 3) (R := ℚ)) pell_fib_trib_GF
  have e₁ : coeff (n + 3) (X ^ 2 * pellGF) = (MetaMathlibExt.pellNumber (n + 1) : ℚ) := by
    rw [coeff_X_pow_mul', ite_eq_left (by omega), show n + 3 - 2 = n + 1 by omega]
    simp [pellGF]
  have e₂ := coeff_X_pow_mul_fibStepGF 2 1 (n + 3)
  have e₃ : coeff (n + 3) (X : PowerSeries ℚ) = 0 := by
    rw [coeff_X, ite_eq_right (by omega)]
  have e₄ : coeff n (pellGF * fibStepGF 3) =
      ∑ j ∈ Finset.range (n + 1), (MetaMathlibExt.pellNumber j : ℚ) * fibStep 3 (n - j) := by
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pellGF, fibStepGF]
  rw [pow_one, show n + 3 - 1 = n + 2 by omega] at e₂
  simp only [map_add, map_sub, coeff_X_pow_mul, e₁, e₂, e₃, e₄] at h
  rw [h]
  simp [fibStepGF]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
