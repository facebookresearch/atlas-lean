/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.FewAttempts

/-!
# Tests for what n attempts per problem can and cannot tell

The tests use no attempts, two attempts, the two laws for $n = 1$ and $n = 2$, and the laws for one
attempt per problem.

* No attempts: the success probability $p$ has no unbiased estimate, a constant has one.
* Two attempts: the estimate of $(2p - 1)^2$ from the number of successes takes the values $1$,
  $-1$, $1$, and its mean is $(2p - 1)^2$.
* pass@n has an unbiased estimate from $n$ attempts.
* One attempt per problem: the law with the probability $1/2$ at each of $0$ and $1$ has the mean
  pass@2 equal to $1/2$, and the point mass at $1/2$ has the mean pass@2 equal to $3/4$. For $n = 1$
  the mean pass@2 under the two laws of the theorem differs by $1/4$.
* Two attempts per problem: the mean pass@3 is $13/18$ under the first law and $7/9$ under the
  second, while the mean pass@2 is the same.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.FewAttemptsTest

open MeasureTheory ProbabilityTheory Finset Polynomial
open Cslib.MachineLearning.VerifiableRewards Cslib.MachineLearning.VerifiableRewards.FewAttempts
open scoped unitInterval

/-- From no attempts, the success probability $p$ has no estimate whose mean is $p$ for every
$p \in [0, 1]$, while the constant $1/2$ has one. -/
theorem no_attempts :
    (¬∃ h : (Fin 0 → Bool) → ℝ, ∀ p : I, attemptMean 0 p h = p) ∧
    ∃ h : (Fin 0 → Bool) → ℝ, ∀ p : I, attemptMean 0 p h = 1 / 2 := by
  refine ⟨fun hex => ?_, ?_⟩
  · have h := ((pass_at_k 0 1).1).1 (by simpa [passAtK] using hex)
    omega
  · obtain ⟨h, hh⟩ := ((unbiased_iff_polynomial 0 (fun _ => 1 / 2)).1).2 ⟨C (1 / 2), by simp,
      fun p => by simp⟩
    exact ⟨h, hh⟩

/-- From two attempts, the estimate of $(2p - 1)^2$ from the number of successes takes the values
$1$, $-1$ and $1$ at $0$, $1$ and $2$ successes, and its mean is $(2p - 1)^2$ for every
$p \in [0, 1]$. -/
theorem square_from_two :
    countEstimate 2 (C 4 * X ^ 2 - C 4 * X + 1) 0 = 1 ∧
    countEstimate 2 (C 4 * X ^ 2 - C 4 * X + 1) 1 = -1 ∧
    countEstimate 2 (C 4 * X ^ 2 - C 4 * X + 1) 2 = 1 ∧
    ∀ p : I, ∫ c, countEstimate 2 (C 4 * X ^ 2 - C 4 * X + 1) c ∂Bin(2, p) = (2 * p - 1) ^ 2 := by
  have hdeg : (C 4 * X ^ 2 - C 4 * X + 1 : ℝ[X]).natDegree ≤ 2 := by
    compute_degree
  have hc : ∀ j, (C 4 * X ^ 2 - C 4 * X + 1 : ℝ[X]).coeff j =
      if j = 2 then 4 else if j = 1 then -4 else if j = 0 then 1 else 0 := by
    intro j
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    rcases j with _ | _ | _ | j <;> simp
  refine ⟨?_, ?_, ?_, fun p => ?_⟩
  · simp only [countEstimate, Finset.sum_range_succ, Finset.sum_range_zero, hc]
    norm_num [Nat.choose]
  · simp only [countEstimate, Finset.sum_range_succ, Finset.sum_range_zero, hc]
    norm_num [Nat.choose]
  · simp only [countEstimate, Finset.sum_range_succ, Finset.sum_range_zero, hc]
    norm_num [Nat.choose]
  · rw [((unbiased_iff_polynomial 2 (fun _ => 0)).2 _ hdeg).1 p]
    simp
    ring

/-- From $n$ attempts, pass@n has an estimate whose mean is pass@n for every success probability in
$[0, 1]$. -/
theorem pass_at_n (n : ℕ) : ∃ h : (Fin n → Bool) → ℝ, ∀ p : I, attemptMean n p h = passAtK n p :=
  ((pass_at_k n n).1).2 le_rfl

/-- For one attempt per problem, the mean pass@2 under the two laws of the success probability for
$n = 1$ differs by $1/4$; with the mean success probability $1/2$, it is $1/2$ when half the
problems are always solved and half never, and $3/4$ when every problem has the success probability
$1/2$. -/
theorem two_laws_one_attempt :
    meanPassAtK (oddLaw 1) 2 - meanPassAtK (evenLaw 1) 2 = 1 / 4 ∧
    meanPassAtK (ENNReal.ofReal (1 / 2) • Measure.dirac 1 +
      ENNReal.ofReal (1 - 1 / 2) • Measure.dirac 0) 2 = 1 / 2 ∧
    meanPassAtK (Measure.dirac ⟨1 / 2, by norm_num, by norm_num⟩) 2 = 3 / 4 := by
  have h := (two_laws 1).2.2.2.2.1 2
  have h1 := ((one_attempt (k := 2) (by norm_num)).2 ⟨1 / 2, by norm_num, by norm_num⟩)
  refine ⟨?_, h1.1, ?_⟩
  · rw [h]
    norm_num [Nat.factorial, Nat.stirlingSecond_self]
  · rw [h1.2.1]
    norm_num [passAtK]

/-- For two attempts per problem, the mean pass@3 is $13/18$ under the law on the points $0$ and
$2/3$ and $7/9$ under the law on the points $1/3$ and $1$, a difference of $1/18$, while the mean
pass@2 is the same under both. -/
theorem pass_three_from_two :
    meanPassAtK (evenLaw 2) 3 = 13 / 18 ∧ meanPassAtK (oddLaw 2) 3 = 7 / 9 ∧
    meanPassAtK (oddLaw 2) 3 - meanPassAtK (evenLaw 2) 3 = 1 / 18 ∧
    meanPassAtK (oddLaw 2) 2 = meanPassAtK (evenLaw 2) 2 := by
  have h3 := (two_laws 2).2.2.2.2.1 3
  have h2 := (two_laws 2).2.2.2.2.1 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [meanPassAtK, evenLaw, integral_finsetSum_measure fun i _ =>
      (integrable_dirac (by simp)).smul_measure (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, integral_smul_measure,
      integral_dirac, gridPoint, passAtK]
    norm_num [Set.projIcc, Nat.choose]
  · rw [meanPassAtK, oddLaw, integral_finsetSum_measure fun i _ =>
      (integrable_dirac (by simp)).smul_measure (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, integral_smul_measure,
      integral_dirac, gridPoint, passAtK]
    norm_num [Set.projIcc, Nat.choose]
  · rw [h3]
    norm_num [Nat.factorial, Nat.stirlingSecond_self]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by norm_num)] at h2
    simp at h2
    linarith

end Cslib.MachineLearning.VerifiableRewards.FewAttemptsTest
