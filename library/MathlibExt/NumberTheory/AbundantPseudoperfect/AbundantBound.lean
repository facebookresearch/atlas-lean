/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.NumberTheory.AbundantPseudoperfect.LiftPerfect
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancyIndex
import Mathlib.Tactic

/-!
# Erdős Problem 825

Bound the divisor sum of a positive integer in terms of the reciprocals
of its distinct prime factors. The resulting sufficient condition for
pseudoperfection gives an absolute constant. The weird number 70 rules
out every constant at most two.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

/-- For prime `p`, bound the abundancy index of any power using
`Nat.abundancyIndex_prime_pow_eq` and `Real.add_one_le_exp`. -/
private lemma prime_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p ^ k).abundancyIndex : ℝ) ≤ Real.exp (2 * (1 / p)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [Nat.abundancyIndex_prime_pow_eq p k hp]
  push_cast
  calc
    _ ≤ (p : ℝ) / (p - 1) := mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity))
    _ ≤ 2 * (1 / (p : ℝ)) + 1 := by field_simp; linarith
    _ ≤ _ := Real.add_one_le_exp _

/-- For a positive integer `n`, its divisor sum is at most `n` times the
exponential of twice the reciprocal sum over its distinct prime factors.
The index factors by `Nat.abundancyIndex_prod`. -/
public theorem sigma_bound {n : ℕ} (hn : 0 < n) :
    (σ 1 n : ℝ) ≤ Real.exp (2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / p) * n := by
  have hprod : n.abundancyIndex =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p).abundancyIndex := by
    conv => lhs; rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    apply Nat.abundancyIndex_prod
    exact (pairwise_subtype_iff_pairwise_set _ _).mp
      (Nat.pairwise_coprime_pow_primeFactors_factorization (n := n))
  rw [← div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  have hindex : (σ 1 n : ℝ) / n = (n.abundancyIndex : ℝ) := by
    rw [Nat.abundancyIndex, ArithmeticFunction.sigma_one_apply]
    push_cast
    rfl
  rw [hindex, hprod, Rat.cast_prod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p h
    rw [Nat.abundancyIndex]
    positivity
  intro p h
  exact prime_bound (Nat.prime_of_mem_primeFactors h) _

end MathlibExt.NumberTheory.AbundantPseudoperfect

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem825Wanted

/-! Ported from FormalConjectures `ErdosProblems/825.lean` and checked against
erdosproblems.com/825. The upstream `answer(True)` is dropped. -/

/-- **Erdős Problem 825.** Write $\sigma(n)$ for the sum of the positive divisors of a positive
integer $n$, and call $n$ pseudoperfect if $n$ is the sum of the elements of some set of proper
divisors of $n$. The statement is the conjunction of two claims: there is a real $C > 0$ such
that every positive integer $n$ with $\sigma(n) > Cn$ is pseudoperfect, and every real $C > 0$
with this property satisfies $C > 2$. -/
def conjecture : Prop :=
  (∃ (C : ℝ) (_ : C > 0),
    ∀ (n) (_ : σ 1 n > C * n),
      Nat.Pseudoperfect n) ∧
  (∀ (C : ℝ), 0 < C →
    (∀ (n : ℕ) (_ : σ 1 n > C * n),
      Nat.Pseudoperfect n) →
    2 < C)

/--
**Erdős Problem 825 on sufficiently abundant numbers.** The statement that there is a real $C > 0$
such that every positive integer $n$ with $\sigma(n) > Cn$ is pseudoperfect, and every real $C > 0$
with this property satisfies $C > 2$. Here $\sigma(n)$ is the sum of the positive divisors of a
positive integer $n$, and $n$ is pseudoperfect if $n$ is the sum of the elements of some set of
proper divisors of $n$.

Corollary 5 (p. 7) of D. Larsen's undated, unrefereed manuscript *Sufficiently abundant
numbers are pseudoperfect* states the first claim even with the weak inequality
$\sigma(n) \ge Cn$. The entry at erdosproblems.com/825 credits Larsen with an affirmative
solution. The second claim comes from the remark on Problem 825 that $\sigma(70) = 144$,
yet no subset of the proper divisors of $70$ sums to $70$.

Source: Daniel Larsen, Sufficiently abundant numbers are pseudoperfect, undated, unrefereed
manuscript (repository commit 18411fce83ce49ee0adbb628de04603e003004f5 of 31 January 2026; PDF blob
e0f990064466e347dea348bc2c6108cbd6a5c906),
https://github.com/Larsen-Daniel/Erdos-825/blob/18411fce83ce49ee0adbb628de04603e003004f5/825.pdf;
T. F. Bloom, Erdős Problems, Problem #825, https://www.erdosproblems.com/825 (read via a cached
copy of 28 November 2026).
-/
public theorem conjecture_holds : conjecture := by
  constructor
  · let u : ℕ := 2 ^ 20
    refine ⟨Real.exp (2 * ((u : ℝ) ^ 20 + 2)), Real.exp_pos _, ?_⟩
    intro n hn
    have hn0 : 0 < n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hn
    apply MathlibExt.NumberTheory.AbundantPseudoperfect.pseudoperfect_of_reciprocals
      hn0 (show 2 ^ 20 ≤ u from le_rfl)
    have he := hn.trans_le (MathlibExt.NumberTheory.AbundantPseudoperfect.sigma_bound hn0)
    have h := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_right he (Nat.cast_nonneg n))
    exact (lt_of_mul_lt_mul_left h (by norm_num)).le
  · intro C _ hC
    by_contra! h
    apply Nat.weird_seventy.2
    apply hC
    have h₇₀ : 2 * 70 < σ 1 70 := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp Nat.weird_seventy.1
    exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg 70)).trans_lt (by exact_mod_cast h₇₀)

end MathlibExt.NumberTheory.ErdosProblem825Wanted
