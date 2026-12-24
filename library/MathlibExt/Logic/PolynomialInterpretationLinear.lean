/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of linear expressions on the positive integers

For polynomial interpretations whose polynomials are all linear, Waldmann's *Automated Reasoning
I* (Section 4.5, p. 117) states a criterion for linear expressions $\sum_i k_i a_i + k$: the
expression is positive for all $a_1, \dots, a_n \ge 1$ exactly when every $k_i$ is nonnegative
and $\sum_i k_i + k$ is positive. This module proves that criterion for integer coefficients and
any finite index set.

## Main results

* `forall_sum_mul_add_pos_iff`: the criterion.

## References

* [U. Waldmann, *Automated Reasoning I* (Section 4.5, p. 117)][waldmann2019ar1]
-/

public section

namespace MathlibExt.Logic.PolynomialInterpretation

open Finset

/-- **Positivity of a linear expression on the positive integers.** Let $\iota$ be a finite set,
let $k_i$ be an integer for each $i \in \iota$ and let $k$ be an integer. Then
$\sum_{i \in \iota} k_i a_i + k > 0$ for every family of natural numbers $a_i \ge 1$
($i \in \iota$) if and only if $k_i \ge 0$ for every $i \in \iota$ and
$\sum_{i \in \iota} k_i + k > 0$.

Source: [U. Waldmann, *Automated Reasoning I* (Section 4.5, p. 117)][waldmann2019ar1], stated
there for the index set $\{1, \dots, n\}$. -/
theorem forall_sum_mul_add_pos_iff {ι : Type*} [Fintype ι] (k : ι → ℤ) (k₀ : ℤ) :
    (∀ a : ι → ℕ, (∀ i, 1 ≤ a i) → 0 < ∑ i, k i * a i + k₀) ↔
      (∀ i, 0 ≤ k i) ∧ 0 < ∑ i, k i + k₀ := by
  classical
  constructor
  · intro h
    have hpos : 0 < ∑ i, k i + k₀ := by simpa using h (fun _ => 1) fun _ => le_rfl
    refine ⟨fun i₀ => ?_, hpos⟩
    by_contra hneg
    -- Raise the `i₀`-th argument by `M = (∑ i, k i + k₀).toNat`: the value drops by at least `M`.
    set M := (∑ i, k i + k₀).toNat
    have hval := h (fun i => 1 + if i = i₀ then M else 0) fun i => by simp
    have hsum : ∑ i, k i * (((1 + if i = i₀ then M else 0 : ℕ)) : ℤ) + k₀ =
        ∑ i, k i + k₀ + k i₀ * M := by
      push_cast
      simp only [mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, Fintype.sum_ite_eq']
      ring
    have hM : ∑ i, k i + k₀ ≤ (M : ℤ) := Int.self_le_toNat _
    have hk : k i₀ ≤ -1 := by omega
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -1 - k i₀) (M.cast_nonneg : (0 : ℤ) ≤ M)]
  · rintro ⟨hk, hpos⟩ a ha
    have hle : ∑ i, k i ≤ ∑ i, k i * a i := sum_le_sum fun i _ => by
      have : (1 : ℤ) ≤ a i := by exact_mod_cast ha i
      nlinarith [hk i]
    linarith

end MathlibExt.Logic.PolynomialInterpretation
