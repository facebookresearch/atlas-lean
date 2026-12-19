/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PadovanPerrinRho
public import Mathlib.FieldTheory.Separable
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characteristic-root formula for Padovan–Perrin coefficients

Lagrange interpolation gives the initial root moments and the characteristic equation gives
the same recurrence as rho. Source: Spreafico, Rachidi and Catarino, INTEGERS 24 (2024),
Article A49, Lemma 5.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

/-- Let $k_1,k_2\in\mathbb C$ and let $p,s\ge 1$ be natural numbers. If the polynomial
$P(X)=X^{s+p}-k_1X^p-k_2$ is separable, then for every natural number $n\ge 1$,
$$\rho(n,s+p)=\sum_{P(\lambda)=0}\frac{\lambda^{n-1}}{P'(\lambda)}.$$ -/
theorem padovanPerrinRho_eq_sum_roots_of_pos (k₁ k₂ : ℂ) (p s : ℕ) (hp : 0 < p)
    (hs : 0 < s) (hsep : (X ^ (s + p) - C k₁ * X ^ p - C k₂).Separable) (n : ℕ)
    (hn : 1 ≤ n) :
    padovanPerrinRho k₁ k₂ p s n =
      ((X ^ (s + p) - C k₁ * X ^ p - C k₂).roots.map fun x =>
        x ^ (n - 1) / (derivative (X ^ (s + p) - C k₁ * X ^ p - C k₂)).eval x).sum := by
  classical
  let r := s + p
  let P : ℂ[X] := X ^ r - C k₁ * X ^ p - C k₂
  have hr : 0 < r := by dsimp [r]; omega
  have hpr : p < r := by dsimp [r]; omega
  have hmonic : P.Monic := by
    change (X ^ r - C k₁ * X ^ p - C k₂).Monic
    rw [show X ^ r - C k₁ * X ^ p - C k₂ = X ^ r + (-C k₁ * X ^ p - C k₂) by ring]
    apply monic_X_pow_add
    have ht : (-C k₁ * X ^ p - C k₂ : ℂ[X]).natDegree ≤ p := by compute_degree
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt ht hpr)
  have hdeg : P.natDegree = r := by
    change (X ^ r - C k₁ * X ^ p - C k₂).natDegree = r
    rw [show X ^ r - C k₁ * X ^ p - C k₂ = X ^ r + (-C k₁ * X ^ p - C k₂) by ring,
      natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · have ht : (-C k₁ * X ^ p - C k₂).natDegree ≤ p := by compute_degree
      simpa using lt_of_le_of_lt ht hpr
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  let S := P.roots.toFinset
  have hSval : S.val = P.roots := by
    change P.roots.dedup = P.roots
    exact hnodup.dedup
  have hcard : S.card = r := by
    rw [show S.card = P.roots.card from Multiset.toFinset_card_of_nodup hnodup,
      ← hsplit.natDegree_eq_card_roots, hdeg]
  have hnodal : P = Lagrange.nodal S id := by
    change P = (S.val.map (fun x => X - C x)).prod
    rw [hSval]
    exact hsplit.eq_prod_roots_of_monic hmonic
  have hderivative (x : ℂ) (hx : x ∈ S) :
      (derivative P).eval x = ∏ j ∈ S.erase x, (x - j) := by
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := S) (v := id) hx
    rw [← hnodal, Lagrange.eval_nodal] at h
    exact h
  let M (j : ℕ) : ℂ := ∑ x ∈ S, x ^ j / (derivative P).eval x
  have hinit (j : ℕ) (hj : j < r) : M j = if r - 1 = j then 1 else 0 := by
    have h := Lagrange.coeff_eq_sum (s := S) (v := id) (fun _ _ _ _ h => h)
      (P := (X : ℂ[X]) ^ j) (by
        simpa only [degree_X_pow, hcard, Nat.cast_withBot, WithBot.coe_lt_coe] using hj)
    rw [hcard, coeff_X_pow] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [eval_pow, eval_X, id_eq]
    rw [hderivative x hx]
  have hroot (x : ℂ) (hx : x ∈ S) : x ^ r = k₁ * x ^ p + k₂ := by
    have hz := (Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    have hz' : x ^ r - k₁ * x ^ p - k₂ = 0 := by simpa [P, Polynomial.IsRoot] using hz
    linear_combination hz'
  have hrec (j : ℕ) : M (j + r) = k₁ * M (j + p) + k₂ * M j := by
    simp only [M, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [pow_add x j r, pow_add x j p, hroot x hx]
    ring
  have hmatch (j : ℕ) : M j = padovanPerrinRho k₁ k₂ p s (j + 1) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < r
      · rw [hinit j hj]
        by_cases he : j + 1 = r
        · rw [ite_eq_left (by omega), he]
          exact (padovanPerrinRho_self k₁ k₂ p s hs).symm
        · rw [ite_eq_right (by omega), padovanPerrinRho_of_lt k₁ k₂ p s (j + 1) (by omega)]
      · let t := j - r
        have hj' : j = t + r := by dsimp [t]; omega
        rw [hj', hrec, ih (t + p) (by omega), ih t (by omega)]
        exact (padovanPerrinRho_add_succ k₁ k₂ p s t hs).symm
  have h := (hmatch (n - 1)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  change padovanPerrinRho k₁ k₂ p s n = (P.roots.map
    (fun x => x ^ (n - 1) / (derivative P).eval x)).sum
  rw [← hSval]
  exact h

-- The original statement retains its nonzero coefficient premise.
set_option linter.unusedVariables false in
/-- **Root formula for the generalized Padovan–Perrin coefficients ρ.** Let $k_1, k_2$ be complex
numbers with $k_2 \neq 0$, let $p, s \ge 1$, and let $P(z) = z^{s+p} - k_1 z^p - k_2$. If $P$ is
separable, that is, has $s + p$ distinct roots $\lambda_1, \dots, \lambda_{s+p}$ in $\mathbb{C}$,
then for every $n \ge s + p$ the Padovan–Perrin coefficient satisfies

$$\rho(n, s + p) = \sum_{i=1}^{s+p} \frac{\lambda_i^{n-1}}{P'(\lambda_i)}.$$

The paper states this for the general $\rho$ of formula (12) attached to an arbitrary
characteristic polynomial $z^r - a_0 z^{r-1} - \cdots - a_{r-1}$; this is its specialization to
the $([k]; p; s)$-Padovan–Perrin coefficients, the case the paper applies.

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Lemma 5 (`integers-2024-A49-lem-5`). -/
theorem padovanPerrinRho_eq_sum_roots (k₁ k₂ : ℂ) (p s : ℕ) (hp : 0 < p)
    (hs : 0 < s) (hk₂ : k₂ ≠ 0) (hsep : (X ^ (s + p) - C k₁ * X ^ p - C k₂).Separable) (n : ℕ)
    (hn : s + p ≤ n) :
    padovanPerrinRho k₁ k₂ p s n =
      ((X ^ (s + p) - C k₁ * X ^ p - C k₂).roots.map fun x =>
        x ^ (n - 1) / (derivative (X ^ (s + p) - C k₁ * X ^ p - C k₂)).eval x).sum := by
  exact padovanPerrinRho_eq_sum_roots_of_pos k₁ k₂ p s hp hs hsep n (by omega)

end MetaMathlibExt
