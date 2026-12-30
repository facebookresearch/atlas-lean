/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FutureDistribution
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Second-order discounted future-state concentration coefficient

Approximate value iteration is analysed with concentration coefficients: how much more mass can the
state law reached from an initial law $\nu$ after $m$ steps, under any choice of deterministic
decision rules, put on a state than a reference law $\mu$ does? These are the coefficients $c(m)$.
Error bounds weight them over all times; the second-order discounted coefficient uses the weights
$(1 - \gamma)^2 m \gamma^{m-1}$, which sum to $1$. Is it then a weighted mean of the $c(m)$, between
$1$ and their supremum?

* `secondOrderConcentration`: for a Markov decision process with finitely many states, a real
  $\gamma$ and laws $\nu$, $\mu$ on the states,
  $C_2(\nu, \mu) = (1 - \gamma)^2 \sum_{m \ge 1} m \gamma^{m-1} c(m)$, in $[0, \infty]$.
* `secondOrderConcentration_mem`: for a Markov decision process with finitely many states, nonempty
  actions and stochastic transitions, probability laws $\nu$ and $\mu$ and $0 \le \gamma < 1$, the
  weights $(1 - \gamma)^2 m \gamma^{m-1}$ sum to $1$, $1 \le C_2(\nu, \mu) \le \sup_{m \ge 1} c(m)$,
  and at $\gamma = 0$ the coefficient is $c(1)$.

**Reading.** For a stochastic Markov decision process with finitely many states and nonempty
actions, probability laws $\nu$ and $\mu$ and $0 \le \gamma < 1$, the second-order coefficient is at
least $1$ and at most the supremum of the coefficients $c(m)$, $m \ge 1$; it is finite when they are
bounded.

## References

* R. Munos, *Performance bounds in $L_p$-norm for approximate value iteration*, SIAM Journal on
  Control and Optimization 46 (2007).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

open Convexity

variable {S A : Type*} [Fintype S]

/-- **Second-order discounted future-state concentration coefficient.** For a Markov decision
process $M$ with finitely many states, a real $\gamma$ and laws $\nu$, $\mu$ on the states, let
$c(m) \in [0, \infty]$ be the future distribution concentration coefficient at time $m$: for
$m \ge 1$ the supremum in $[0, \infty]$ of the ratios $(\nu P^{\pi_1} \cdots P^{\pi_m})(y) / \mu(y)$
over deterministic decision rules $\pi_1, \dots, \pi_m$ and states $y$, with $0/0 = 0$,
$u/0 = \infty$ for $u > 0$ and a negative numerator counted as $0$ (the largest ratio when the
actions are finite and nonempty), and $c(0) = 1$. Then
$C_2(\nu, \mu) = (1 - \gamma)^2 \sum_{m \ge 1} m \gamma^{m-1} c(m) \in [0, \infty]$, with
$0 \cdot \infty = 0$; the term $m = 0$ of the series has weight $0$. For $0 \le \gamma < 1$ this is
the coefficient of the title; for other real $\gamma$ the same expression is evaluated with every
negative weight replaced by $0$.

Source: R. Munos, *Performance bounds in $L_p$-norm for approximate value iteration*, SIAM Journal
on Control and Optimization 46 (2007); written here with the coefficients $c(m)$ of the future
distribution. -/
noncomputable def secondOrderConcentration (M : MDP S A ℝ) (γ : ℝ) (ν μ : StdSimplex ℝ S) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((1 - γ) ^ 2) *
    ∑' m : ℕ, ENNReal.ofReal (m * γ ^ (m - 1)) * futureDistributionCoefficient M ν μ m

-- The weights `m γ^(m-1)` sum to `1 / (1 - γ)^2`.
private lemma hasSum_weights {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    HasSum (fun m : ℕ => (m : ℝ) * γ ^ (m - 1)) (1 / (1 - γ) ^ 2) := by
  have hn : ‖γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one h0 h1)
  have e : (fun n : ℕ => (n : ℝ) * γ ^ n + γ ^ n) =
      fun n => ((n + 1 : ℕ) : ℝ) * γ ^ (n + 1 - 1) := by
    funext n
    push_cast
    ring
  rw [e] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert h using 1
  have : 1 - γ ≠ 0 := by linarith
  field_simp
  ring

-- Each future distribution coefficient at a positive time is at least one.
private lemma one_le_futureDistributionCoefficient [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) (ν μ : StdSimplex ℝ S) (m : ℕ) :
    1 ≤ futureDistributionCoefficient M ν μ (m + 1) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  let π : Fin (m + 1) → S → A := fun _ _ => a
  set q := futureStateWeights M ν (m + 1) π with hq
  obtain ⟨hq0, hq1⟩ := futureStateWeights_stochastic hM ν (m + 1) π
  set s := Finset.univ.filter fun y => 0 < q y with hs
  have hsum : ∑ y ∈ s, q y = 1 := by
    rw [← hq1, Finset.sum_filter_of_ne]
    intro y _ hy
    exact lt_of_le_of_ne (hq0 y) (Ne.symm hy)
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hle : ∑ y ∈ s, μ.weights y ≤ ∑ y ∈ s, q y := by
    rw [hsum, ← μ.total_of_fintype]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun y _ _ => μ.weights_nonneg y
  obtain ⟨y, hy, hμq⟩ := Finset.exists_le_of_sum_le hne hle
  have hqy : 0 < q y := (Finset.mem_filter.mp hy).2
  refine le_trans ?_ (futureWeightRatio_le_coefficient M ν μ m π y)
  rw [futureWeightRatio]
  rcases eq_or_lt_of_le (μ.weights_nonneg y) with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hqy)]
    exact le_top
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hpos))
      (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact ENNReal.ofReal_le_ofReal hμq

-- At discount zero only the first coefficient counts.
private lemma secondOrderConcentration_zero (M : MDP S A ℝ) (ν μ : StdSimplex ℝ S) :
    secondOrderConcentration M 0 ν μ = futureDistributionCoefficient M ν μ 1 := by
  rw [secondOrderConcentration, tsum_eq_single 1]
  · simp
  · intro m hm
    rcases m with _ | _ | m
    · simp
    · exact absurd rfl hm
    · simp

/-- **For a stochastic Markov decision process with finitely many states and nonempty actions,
probability laws $\nu$, $\mu$ and $0 \le \gamma < 1$, the weights of the second-order coefficient
sum to $1$, the coefficient lies between $1$ and the supremum of the coefficients $c(m)$, $m \ge 1$,
and at discount $0$ it is $c(1)$.** Let $M$ be a Markov decision process with finitely many states,
nonempty actions and stochastic transitions, let $\nu$ and $\mu$ be probability laws on the states,
let $0 \le \gamma < 1$, and let $c(m)$ and $C_2(\nu, \mu)$ be the future distribution concentration
coefficients and the second-order discounted coefficient. Then:

1. the weights $(1 - \gamma)^2 m \gamma^{m-1}$, $m \ge 0$, sum to $1$;
2. $1 \le C_2(\nu, \mu)$;
3. $C_2(\nu, \mu) \le \sup_{m \ge 1} c(m)$;
4. at discount $0$, $C_2(\nu, \mu) = c(1)$.

Source: in substance, the definition of the coefficient is in R. Munos, *Performance bounds in
$L_p$-norm for approximate value iteration*, SIAM Journal on Control and Optimization 46 (2007).
Derived here: items 1 to 4, with their proofs. -/
theorem secondOrderConcentration_mem [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (ν μ : StdSimplex ℝ S) :
    HasSum (fun m : ℕ => (1 - γ) ^ 2 * (m * γ ^ (m - 1))) 1 ∧
      1 ≤ secondOrderConcentration M γ ν μ ∧
      secondOrderConcentration M γ ν μ ≤ ⨆ m : ℕ, futureDistributionCoefficient M ν μ (m + 1) ∧
      secondOrderConcentration M 0 ν μ = futureDistributionCoefficient M ν μ 1 := by
  have hw := hasSum_weights h0 h1
  have hpos : 0 < (1 - γ) ^ 2 := by have : 0 < 1 - γ := by linarith
                                    positivity
  have hw1 : HasSum (fun m : ℕ => (1 - γ) ^ 2 * (m * γ ^ (m - 1))) 1 := by
    convert hw.mul_left ((1 - γ) ^ 2) using 1
    field_simp
  -- the weights in `ℝ≥0∞`
  have hwE : ∑' m : ℕ, ENNReal.ofReal (m * γ ^ (m - 1)) = ENNReal.ofReal (1 / (1 - γ) ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hw.summable).symm.trans
      (by rw [hw.tsum_eq])
  have hmul : ENNReal.ofReal ((1 - γ) ^ 2) * ENNReal.ofReal (1 / (1 - γ) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]
  refine ⟨hw1, ?_, ?_, secondOrderConcentration_zero M ν μ⟩
  · calc (1 : ℝ≥0∞) =
          ENNReal.ofReal ((1 - γ) ^ 2) * ∑' m : ℕ, ENNReal.ofReal (m * γ ^ (m - 1)) * 1 := by
          simp only [mul_one, hwE, hmul]
      _ ≤ secondOrderConcentration M γ ν μ := by
          rw [secondOrderConcentration]
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun m => ?_) (by simp)
          rcases m with _ | m
          · simp
          · exact mul_le_mul_of_nonneg_left (one_le_futureDistributionCoefficient hM ν μ m)
              (by simp)
  · set C := ⨆ m : ℕ, futureDistributionCoefficient M ν μ (m + 1)
    calc secondOrderConcentration M γ ν μ ≤
          ENNReal.ofReal ((1 - γ) ^ 2) * ∑' m : ℕ, ENNReal.ofReal (m * γ ^ (m - 1)) * C := by
          rw [secondOrderConcentration]
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun m => ?_) (by simp)
          rcases m with _ | m
          · simp
          · exact mul_le_mul_of_nonneg_left
              (le_iSup (fun m : ℕ => futureDistributionCoefficient M ν μ (m + 1)) m) (by simp)
      _ = C := by rw [ENNReal.tsum_mul_right, hwE, ← mul_assoc, hmul, one_mul]

end Cslib.Algorithms.Lean.MarkovDecision
