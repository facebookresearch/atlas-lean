/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algorithms.AssignmentDualGap
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Epsilon-complementary slackness for the assignment problem

For integer costs and integer object prices, the row potential of a person is the least
price-adjusted cost over all objects. A permutation and prices satisfy epsilon-complementary
slackness when every person's assigned adjusted cost is within the tolerance of that row
potential. Such a permutation costs at most `n * ε` more than any other permutation.
-/

@[expose] public section

namespace AssignmentDual

/-- **Row potential induced by object prices.** For integer costs `c` and object prices `p`,
the row potential of person `i` is $\min_k (c(i,k) + p(k))$. -/
def rowPotential {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun k ↦ c i k + p k

/-- **Epsilon-complementary slackness for the square assignment problem.** For integer costs
`c`, integer object prices `p`, a permutation `σ` and a real tolerance `ε`: `ε ≥ 0`, and for
every person `i` the assigned adjusted cost `c i (σ i) + p (σ i)` is at most
`rowPotential c p i + ε`. -/
def epsilonComplementarySlackness {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ i, ((c i (σ i) + p (σ i) : ℤ) : ℝ) ≤ (rowPotential c p i : ℝ) + ε

/-- **Epsilon-complementary slackness implies near-optimality.** Let $c(i,j)$ be integer costs
and $p(j)$ integer object prices, for persons $i$ and objects $j$ in $\{0,\dots,n-1\}$, and let
a permutation $\sigma$ of $\{0,\dots,n-1\}$ and the prices $p$ satisfy epsilon-complementary
slackness with a real tolerance $\varepsilon$ (which includes $\varepsilon \ge 0$). Then for
every permutation $\tau$ of $\{0,\dots,n-1\}$,

$$
\sum_i c(i,\sigma(i)) \le \sum_i c(i,\tau(i)) + n\varepsilon .
$$

In particular, if every cost $c(i,j)$ is a multiple of $n+1$ and $\varepsilon = 1$, then
$\sum_i c(i,\sigma(i)) \le \sum_i c(i,\tau(i))$ for every permutation $\tau$, so $\sigma$ is
optimal. For $n = 0$ both sums are empty.

Source: D. P. Bertsekas, *Network Optimization: Continuous and Discrete Models*, Athena
Scientific (1998) (not read; unverified). The proof is derived here. -/
theorem near_optimal_of_epsilonComplementarySlackness {n : ℕ} {c : Fin n → Fin n → ℤ}
    {p : Fin n → ℤ} {σ : Equiv.Perm (Fin n)} {ε : ℝ}
    (h : epsilonComplementarySlackness c p σ ε) :
    (∀ τ : Equiv.Perm (Fin n),
      ((∑ i, c i (σ i) : ℤ) : ℝ) ≤ ((∑ i, c i (τ i) : ℤ) : ℝ) + n * ε) ∧
    ((∀ i j, ((n : ℤ) + 1) ∣ c i j) → ε = 1 →
      ∀ τ : Equiv.Perm (Fin n), ∑ i, c i (σ i) ≤ ∑ i, c i (τ i)) := by
  have gap : ∀ τ : Equiv.Perm (Fin n),
      ((∑ i, c i (σ i) : ℤ) : ℝ) ≤ ((∑ i, c i (τ i) : ℤ) : ℝ) + n * ε := by
    intro τ
    have step : ∀ i, ((c i (σ i) : ℤ) : ℝ) + (p (σ i) : ℝ) ≤
        ((c i (τ i) : ℤ) : ℝ) + (p (τ i) : ℝ) + ε := by
      intro i
      have hrow : rowPotential c p i ≤ c i (τ i) + p (τ i) :=
        Finset.inf'_le _ (Finset.mem_univ (τ i))
      have hrow' : (rowPotential c p i : ℝ) ≤ ((c i (τ i) + p (τ i) : ℤ) : ℝ) := by
        exact_mod_cast hrow
      have hi := h.2 i
      push_cast at hi hrow'
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ step i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [Equiv.sum_comp σ (fun j ↦ (p j : ℝ)), Equiv.sum_comp τ (fun j ↦ (p j : ℝ))] at hsum
    rw [Int.cast_sum, Int.cast_sum]
    linarith
  refine ⟨gap, fun hdvd hε τ ↦ ?_⟩
  have hgap : ∑ i, c i (σ i) ≤ ∑ i, c i (τ i) + n := by
    have := gap τ
    rw [hε, mul_one] at this
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ((n : ℤ) + 1) ∣ ∑ i, c i (σ i) - ∑ i, c i (τ i) :=
    dvd_sub (Finset.dvd_sum fun i _ ↦ hdvd i (σ i)) (Finset.dvd_sum fun i _ ↦ hdvd i (τ i))
  have hn : (0 : ℤ) < (n : ℤ) + 1 := by positivity
  have hk1 : k < 1 := by
    by_contra hk1
    nlinarith [not_lt.mp hk1]
  nlinarith

end AssignmentDual
