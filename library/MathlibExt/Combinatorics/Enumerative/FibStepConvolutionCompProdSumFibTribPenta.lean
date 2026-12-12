/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepMulAdd

/-!
# Triple convolutions with Fibonacci and tribonacci factors

For natural numbers `n ≥ 5`, twice the sum over triples of nonnegative integers with
sum `n - 5` of the products of the Fibonacci, tribonacci and pentanacci numbers is a linear
combination of their shifted terms. The proof clears the three generating-function denominators and
compares coefficients. For every natural number `n`, the triple convolution of the Fibonacci,
tribonacci and tetranacci numbers at `n` also has a closed form in shifted terms. For this
convolution we clear two denominators in the Fibonacci–tetranacci product, then use the
consecutive-triple generating-function identity.

## References

* Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step
  Numbers", *Journal of Integer Sequences* 27 (2024), Article 24.8.8, pp. 1–29,
  Theorem 29 (p. 19). The denominator equations are in §1 (p. 2).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=19>.
  The tetranacci case is Theorem 26, equation (33) (p. 18), using the consecutive-order identity
  from Theorem 24 and the generating-function form of Corollary 9, equation (14) (p. 8).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.pdf#page=18>.
* The Lean proof follows the denominator-clearing argument of `fibStepGF_four` and uses
  `cast_compProdSum_fibStep` from
  `MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumEven`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

-- Clear the three denominators and check the resulting polynomial identity.
private lemma fibStepGF_fib_trib_penta :
    2 * (X ^ 5 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 5)) =
      fibStepGF 5 - X ^ 1 * fibStepGF 5 + X ^ 2 * fibStepGF 5 -
        fibStepGF 3 - X ^ 2 * fibStepGF 3 + X ^ 1 * fibStepGF 2 := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  have hD₀ (m : ℕ) : D m ≠ 0 := one_sub_sum_X_pow_ne_zero m
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hD₀ 2) (hD₀ 3)) (hD₀ 5))
  calc
    _ = 2 * X ^ 5 * (D 2 * fibStepGF 2) * (D 3 * fibStepGF 3) * (D 5 * fibStepGF 5) := by ring
    _ = (1 - X + X ^ 2) * D 2 * D 3 * (D 5 * fibStepGF 5) -
        (1 + X ^ 2) * D 2 * D 5 * (D 3 * fibStepGF 3) +
        X * D 3 * D 5 * (D 2 * fibStepGF 2) := by
      simp only [hD]
      norm_num [D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Triple convolution of the Fibonacci 2-, 3- and 5-step numbers.** Let $F_j$, $T_j$ and $P_j$
be the Fibonacci $2$-, $3$- and $5$-step numbers, where the Fibonacci $k$-step numbers start
$0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative index being
$0$). For every natural number $n \ge 5$,

$$2 \sum_{k_1 + k_2 + k_3 = n - 5} F_{k_1} T_{k_2} P_{k_3} =
P_n - P_{n-1} + P_{n-2} - T_n - T_{n-2} + F_{n-1},$$

where the sum runs over all triples $(k_1, k_2, k_3)$ of natural numbers with
$k_1 + k_2 + k_3 = n - 5$.

The paper prints this identity with a factor $\tfrac{1}{2}$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 29. -/
theorem two_mul_compProdSum_fib_trib_penta (n : ℕ)
    (hn : 5 ≤ n) :
    2 * compProdSum
        (fun i k => ![fibStep 2, fibStep 3, fibStep 5] i k) (n - 5) =
      fibStep 5 n - fibStep 5 (n - 1) + fibStep 5 (n - 2) -
        fibStep 3 n - fibStep 3 (n - 2) + fibStep 2 (n - 1) := by
  have h := congrArg (coeff n (R := ℚ)) fibStepGF_fib_trib_penta
  have h₀ (m : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) := by
    simpa using coeff_X_pow_mul_fibStepGF m 0 n
  simp only [map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul_fibStepGF, h₀] at h
  rw [coeff_X_pow_mul', ite_eq_left hn] at h
  have hs : (fun i k => ![fibStep 2, fibStep 3, fibStep 5] i k) =
      (fun (i : Fin 3) k => fibStep (![2, 3, 5] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  exact h

-- Clear the two denominators for the Fibonacci–tetranacci product in equation (14).
private lemma X_mul_fibStepGF_two_mul_four :
    X * (fibStepGF 2 * fibStepGF 4) =
      fibStepGF 4 + X ^ 2 * fibStepGF 4 - fibStepGF 2 := by
  let D (m : ℕ) : PowerSeries ℚ := 1 - ∑ j ∈ Finset.Icc 1 m, X ^ j
  have hD (m : ℕ) : D m * fibStepGF m = X := one_sub_sum_X_pow_mul_fibStepGF m
  apply mul_left_cancel₀ (mul_ne_zero (one_sub_sum_X_pow_ne_zero 2) (one_sub_sum_X_pow_ne_zero 4))
  calc
    _ = X * ((D 2 * fibStepGF 2) * (D 4 * fibStepGF 4)) := by ring
    _ = (1 + X ^ 2) * D 2 * (D 4 * fibStepGF 4) - D 4 * (D 2 * fibStepGF 2) := by
      simp only [hD]
      norm_num [D, Finset.sum_Icc_succ_top]
      ring
    _ = _ := by ring

/-- **Closed form of the Fibonacci–tribonacci–tetranacci triple sum.** Write $F_k$, $T_k$ and
$Q_k$ for the Fibonacci $2$-, $3$- and $4$-step numbers, and write $\sum_{K(3,n)}$ for a sum over
all $(k_1, k_2, k_3) \in \mathbb{N}^3$ with $k_1 + k_2 + k_3 = n$. For every natural number $n$,
$$
\sum_{K(3,n)} F_{k_1} T_{k_2} Q_{k_3} = Q_{n+4} + Q_{n+2} - T_{n+5} + F_{n+3}.
$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Theorem 26. -/
theorem compProdSum_fib_trib_tetra (n : ℕ) :
    compProdSum (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) n =
      fibStep 4 (n + 4) + fibStep 4 (n + 2) - fibStep 3 (n + 5) +
        fibStep 2 (n + 3) := by
  have h := fibStepGF_triple_consecutive 2 (by decide)
  have hF : (1 - X - X ^ 2) * fibStepGF 2 = X := by
    simpa [Finset.sum_Icc_succ_top, sub_add_eq_sub_sub] using one_sub_sum_X_pow_mul_fibStepGF 2
  have hGF : X ^ 5 * (fibStepGF 2 * fibStepGF 3 * fibStepGF 4) =
      X ^ 1 * fibStepGF 4 + X ^ 3 * fibStepGF 4 - fibStepGF 3 + X ^ 2 * fibStepGF 2 + X := by
    calc
      _ = X ^ 2 * fibStepGF 2 * fibStepGF 4 - fibStepGF 3 + fibStepGF 2 := by
        simpa only [mul_assoc] using h
      _ = X * (X * (fibStepGF 2 * fibStepGF 4)) - fibStepGF 3 + fibStepGF 2 := by ring
      _ = _ := by
        rw [X_mul_fibStepGF_two_mul_four]
        linear_combination hF
  have hc := congrArg (coeff (n + 5) (R := ℚ)) hGF
  rw [coeff_X_pow_mul] at hc
  simp only [map_add, map_sub, coeff_X_pow_mul_fibStepGF, coeff_fibStepGF, coeff_X,
    ite_eq_right (show n + 5 ≠ 1 by omega), add_zero, show n + 5 - 1 = n + 4 by omega,
    show n + 5 - 3 = n + 2 by omega, show n + 5 - 2 = n + 3 by omega] at hc
  have hs : (fun i k => ![fibStep 2, fibStep 3, fibStep 4] i k) =
      (fun (i : Fin 3) k => fibStep (![2, 3, 4] i) k) := by
    funext i k
    fin_cases i <;> rfl
  rw [hs]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [cast_compProdSum_fibStep, Fin.prod_univ_three]
  -- The remaining Fibonacci term has the shift inherited from equation (14).
  exact hc

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
