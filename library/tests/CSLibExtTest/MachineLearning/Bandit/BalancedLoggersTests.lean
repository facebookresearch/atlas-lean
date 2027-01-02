/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.BalancedLoggers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the balance heuristic with several logging policies

* With a single logger the balanced estimate and the estimate that weights each draw by its own law
  are the same.
* For the laws $(1/2, 1/2)$ and $(9/10, 1/10)$, with $\pi$ uniform and $f = 1$, the three variances
  of the chain are $34/441 < 2/21 < 4/9$.
* For the laws $(1, 0)$ and $(0, 1)$, which do not charge every point, the mixture charges every
  point: the balanced estimate has mean $1$, the value of $\pi$, while the estimate that weights
  each draw by its own law has mean $1/2$.

The first example holds for every law, target and function, taken as variables; every hypothesis
of the other examples is proved.
-/

namespace CSLibExtTest.MachineLearning.Bandit.BalancedLoggers

open Finset MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.Bandit.BalancedLoggers
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)

/-- With a single logger the balanced estimate is the estimate that weights each draw by its own
law. -/
example {Y D : Type} [Fintype Y] [Fintype D] [Nonempty D] (q₀ π f : Y → ℝ) :
    balancedEstimate (fun _ : D => q₀) π f = naiveEstimate (fun _ : D => q₀) π f := by
  have hN : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : mixture (fun _ : D => q₀) = q₀ := by
    funext y
    simp only [mixture, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  funext ω
  simp only [balancedEstimate, naiveEstimate, e]

/-- For the laws $(1/2, 1/2)$ and $(9/10, 1/10)$, with $\pi$ uniform and $f = 1$, the variances of
the chain are $34/441$, $2/21$ and $4/9$. -/
example :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → ℝ := fun _ => 1
    let q : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![9 / 10, 1 / 10]]
    variance (productDist q) (balancedEstimate q π f) = 34 / 441 ∧
    variance (productDist fun _ : Fin 2 => mixture q)
      (naiveEstimate (fun _ : Fin 2 => mixture q) π f) = 2 / 21 ∧
    variance (productDist q) (naiveEstimate q π f) = 4 / 9 := by
  intro π f q
  have h1 : ∀ d, ∑ y, q d y = 1 := fun d => by
    fin_cases d <;> simp [q, Fin.sum_univ_two] <;> norm_num
  have hcov : ∀ d y, π y * f y ≠ 0 → 0 < q d y := fun d y _ => by
    fin_cases d <;> fin_cases y <;> simp [q]
  obtain ⟨-, -, h3, -, h5⟩ := variance_balanced_le_mixture_le_naive q h1 π f hcov
  refine ⟨balanced_and_weighted_examples.1, ?_, ?_⟩
  · rw [h3]
    simp [mixture, q, π, f, Fin.sum_univ_two]
    norm_num
  · rw [h5]
    simp [q, π, f, Fin.sum_univ_two]
    norm_num

/-- For the laws $(1, 0)$ and $(0, 1)$ the mixture charges every point: the balanced estimate has
mean $1$, while the estimate that weights each draw by its own law has mean $1/2$. -/
example :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → ℝ := fun _ => 1
    let q : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    expectation (productDist q) (balancedEstimate q π f) = 1 ∧
    expectation (productDist q) (naiveEstimate q π f) = 1 / 2 := by
  intro π f q
  have h1 : ∀ d, ∑ y, q d y = 1 := fun d => by
    fin_cases d <;> simp [q, Fin.sum_univ_two]
  have hm : ∀ y, 0 < mixture q y := fun y => by
    fin_cases y <;> simp [mixture, q, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [(balancedEstimate_mean_variance q h1 π f fun y _ => hm y).1]
    simp [π, f, Fin.sum_univ_two]
    norm_num
  · -- the draws are sure: the first gives `0` and the second `1`
    have hω : ∀ ω : Fin 2 → Fin 2, ω ≠ ![0, 1] → productDist q ω = 0 := by
      intro ω hω
      have : ω 0 ≠ 0 ∨ ω 1 ≠ 1 := by
        by_contra h
        push Not at h
        exact hω (funext fun d => by fin_cases d <;> simp [h.1, h.2])
      simp only [productDist, Fin.prod_univ_two]
      rcases this with h | h
      · have : ω 0 = 1 := by omega
        simp [q, this]
      · have : ω 1 = 0 := by omega
        simp [q, this]
    rw [expectation, Fintype.sum_eq_single ![0, 1] fun ω h => by rw [hω ω h, zero_mul]]
    simp [productDist, naiveEstimate, q, π, f, Fin.prod_univ_two, Fin.sum_univ_two]

end CSLibExtTest.MachineLearning.Bandit.BalancedLoggers
