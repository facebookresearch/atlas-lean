/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Convolution of the Pell and Fibonacci numbers

The generating function `P` of the Pell numbers satisfies `(1 - 2X - X²) P = X`, and the generating
function `F` of the Fibonacci numbers satisfies `(1 - X - X²) F = X`. Clearing both denominators,
`P F = P - F`, and the claim is the coefficient of `Xⁿ`.

## References

* [R. Frontczak and K. Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers* (Theorem 21 and proof, p. 14; Corollary 22, p. 15)][frontczak2024fibonacci].
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

/-- **Generating function of the Pell numbers.** The formal power series
$\mathcal{P}(X) = \sum_{n=0}^{\infty} \mathcal{P}_n X^n \in \mathbb{Q}\llbracket X \rrbracket$,
where $\mathcal{P}_0 = 0$, $\mathcal{P}_1 = 1$, and
$\mathcal{P}_{n+2} = 2\mathcal{P}_{n+1} + \mathcal{P}_n$.

Source: [R. Frontczak and K. Gryszka, *General Convolution Sums Involving Fibonacci m-Step
Numbers* (Theorem 21 and proof, p. 14)][frontczak2024fibonacci]. -/
public noncomputable def pellGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (MetaMathlibExt.pellNumber n : ℚ)

/-- **Denominator identity for the Pell generating function.** The generating function
`pellGF` satisfies $(1 - 2X - X^2) \mathcal{P}(X) = X$ in $\mathbb{Q}\llbracket X \rrbracket$.

Source: [R. Frontczak and K. Gryszka, *General Convolution Sums Involving Fibonacci m-Step
Numbers* (Theorem 21 and proof, p. 14)][frontczak2024fibonacci]. -/
public lemma pellGF_denom : (1 - 2 * X - X ^ 2) * pellGF = X := by
  have e : (1 - 2 * X - X ^ 2) * pellGF = pellGF - X * pellGF - X * pellGF - X * (X * pellGF) := by
    ring
  rw [e]
  ext n
  rcases n with _ | _ | n
  · simp [pellGF, MetaMathlibExt.pellNumber]
  · simp [pellGF, MetaMathlibExt.pellNumber, coeff_succ_X_mul]
  · simp only [map_sub, coeff_succ_X_mul, pellGF, coeff_mk, coeff_X]
    simp [MetaMathlibExt.pellNumber]
    ring

private lemma fibGF_denom : (1 - X - X ^ 2) * fibStepGF 2 = X := by
  have h := one_sub_sum_X_pow_mul_fibStepGF 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, pow_one] at h
  linear_combination h

private lemma pell_mul_fib : pellGF * fibStepGF 2 = pellGF - fibStepGF 2 := by
  have h1 : (1 - 2 * X - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
    simp at this
  have h2 : (1 - X - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
    simp at this
  apply mul_left_cancel₀ (mul_ne_zero h1 h2)
  linear_combination ((1 - X - X ^ 2) * fibStepGF 2 - (1 - X - X ^ 2)) * pellGF_denom +
    (X + (1 - 2 * X - X ^ 2)) * fibGF_denom

/-- **Convolution of the Pell numbers with the Fibonacci numbers.** Let $\mathcal{P}_j$ be the
Pell numbers ($\mathcal{P}_0 = 0$, $\mathcal{P}_1 = 1$,
$\mathcal{P}_{j+2} = 2\mathcal{P}_{j+1} + \mathcal{P}_j$) and $F_j$ the Fibonacci numbers
($F_0 = 0$, $F_1 = 1$, $F_{j+2} = F_{j+1} + F_j$), that is, the Fibonacci $2$-step numbers. For
every natural number $n$,

$$\sum_{j=0}^{n} \mathcal{P}_j \, F_{n-j} = \mathcal{P}_n - F_n.$$

Source: [R. Frontczak and K. Gryszka, *General Convolution Sums Involving Fibonacci m-Step
Numbers* (Corollary 22, p. 15)][frontczak2024fibonacci]. -/
public theorem sum_pell_mul_fib (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (MetaMathlibExt.pellNumber j : ℤ) * fibStep 2 (n - j) =
      (MetaMathlibExt.pellNumber n : ℤ) - fibStep 2 n := by
  have hc := congrArg (coeff n (R := ℚ)) pell_mul_fib
  rw [map_sub] at hc
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pellGF, fibStepGF,
    coeff_mk] at hc
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  exact hc

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
