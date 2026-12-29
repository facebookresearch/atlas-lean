/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MomentumValueIteration
import MathlibExt.Probability.KolmogorovCycleNecessity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for value iteration with momentum

Every hypothesis of the theorems is proved in these tests.

* For the discount $3/5$: the step is $10/9$, the rate is $1/3$ and $2\rho + \rho^2 = 7/9$; the
  discount $3/5$ is below $1/\sqrt 2$ and the discount $3/4$ above it, where
  $\rho (1 + \sqrt 2) > 1$.
* The cycle of $2$ states is in detailed balance with the weights $(1, 1)$, and the weighted bound
  for it with the discount $3/5$ has the factor $(1/3)^k$.
* A stochastic matrix on $\{0, \dots, M\}$ in detailed balance with a probability distribution
  satisfies the hypotheses of the weighted bound.
* With the weights $0$ the weighted norm is $0$.
* On the cycle of $4$ states with the discount $3/5$ the iterates converge to the value for every
  reward and every start; with the discount $3/4$ they do not.
* On the cycle of $8$ states with the discount $3/4$ some starts give an error that tends to
  infinity.
-/

open Filter Topology Matrix
open Cslib.Algorithms.Lean.MarkovDecision.MomentumValueIteration
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (mrpValue)

/-! ### The discounts $3/5$ and $3/4$ -/

-- The root `√(1 - (3/5)^2)` is `4/5`.
private lemma root_three_fifths : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example : step (3 / 5) = 10 / 9 := by
  rw [step, root_three_fifths]
  norm_num

-- The rate for the discount `3/5`.
private lemma rate_three_fifths : rate (3 / 5) = 1 / 3 := by
  rw [rate, root_three_fifths]
  norm_num

example : 2 * rate (3 / 5) + rate (3 / 5) ^ 2 = 7 / 9 := by
  rw [rate_three_fifths]
  norm_num

-- The discount `3/5` is below `1 / √2`.
private lemma three_fifths_lt : (3 / 5 : ℝ) < 1 / √2 := by
  rw [one_div, ← Real.sqrt_inv, Real.lt_sqrt (by norm_num)]
  norm_num

-- The discount `3/4` is above `1 / √2`.
private lemma lt_three_fourths : 1 / √2 < (3 / 4 : ℝ) := by
  rw [one_div, ← Real.sqrt_inv, Real.sqrt_lt' (by norm_num)]
  norm_num

example : 1 < rate (3 / 4) * (1 + √2) :=
  (step_and_rate (by norm_num) (by norm_num)).2.2.2.2.2.2 lt_three_fourths

/-! ### Chains in detailed balance -/

-- The cycle of two states is in detailed balance with the weights `(1, 1)`.
private lemma two_cycle_balance :
    ProbabilityTheory.IsDetailedBalance (fun _ => (1 : ℝ))
      ((Equiv.addRight (1 : ZMod 2)).permMatrix ℝ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

-- The cycle of two states.
private noncomputable abbrev twoCycle : Matrix (ZMod 2) (ZMod 2) ℝ :=
  (Equiv.addRight (1 : ZMod 2)).permMatrix ℝ

-- Its value for the discount `3/5`.
private noncomputable abbrev twoValue (r : ZMod 2 → ℝ) : ZMod 2 → ℝ :=
  mrpValue twoCycle permMatrix_mem_rowStochastic (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) < 1) r

example (r V₀ V₁ : ZMod 2 → ℝ) (k : ℕ) :
    wnorm (fun _ => (1 : ℝ))
      (momentumVI twoCycle r (3 / 5) (step (3 / 5)) (step (3 / 5) - 1) V₀ V₁ k - twoValue r) ≤
      (1 / 3) ^ k * (wnorm (fun _ => (1 : ℝ)) (V₀ - twoValue r) +
        k * √(energy twoCycle (fun _ => (1 : ℝ)) ((1 / 3 : ℝ)⁻¹ • (V₁ - twoValue r))
          (V₀ - twoValue r))) := by
  have h := (reversible_error_le permMatrix_mem_rowStochastic (fun _ => zero_le_one)
    two_cycle_balance (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num) r V₀ V₁).2 k
  rw [rate_three_fifths] at h
  exact h

example (M : ℕ) (P : StochasticMatrix M) (π : StochasticMatrix.Distribution M)
    (h : P.DetailedBalance π) :
    P.prob ∈ rowStochastic ℝ (Fin (M + 1)) ∧ (∀ i, 0 ≤ π.val i) ∧
      ProbabilityTheory.IsDetailedBalance π.val P.prob :=
  ⟨mem_rowStochastic_iff_sum.2 ⟨P.nonneg, P.row_sum⟩, π.nonneg, h⟩

example (u : Fin 3 → ℝ) : wnorm (fun _ => (0 : ℝ)) u = 0 := by
  simp [wnorm, MathlibExt.Probability.AbsoluteSpectralGap.weightedPairing_eq_sum]

/-! ### Cycles -/

example (r V₀ V₁ : ZMod 4 → ℝ) :
    Tendsto (momentumVI ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) r (3 / 5) (step (3 / 5))
      (step (3 / 5) - 1) V₀ V₁) atTop
        (𝓝 (mrpValue ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) permMatrix_mem_rowStochastic
          (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (3 / 5 : ℝ) < 1) r)) :=
  (cycle_four_iff (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num)).2 three_fifths_lt r V₀ V₁

example : ¬ ∀ r V₀ V₁ : ZMod 4 → ℝ,
    Tendsto (momentumVI ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) r (3 / 4) (step (3 / 4))
      (step (3 / 4) - 1) V₀ V₁) atTop
        (𝓝 (mrpValue ((Equiv.addRight (1 : ZMod 4)).permMatrix ℝ) permMatrix_mem_rowStochastic
          (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) r)) := fun h =>
  absurd ((cycle_four_iff (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)).1 h)
    (not_lt.2 lt_three_fourths.le)

example (r : ZMod 8 → ℝ) : ∃ V₀ V₁ : ZMod 8 → ℝ,
    Tendsto (fun k => ‖momentumVI ((Equiv.addRight (1 : ZMod 8)).permMatrix ℝ) r (3 / 4)
      (step (3 / 4)) (step (3 / 4) - 1) V₀ V₁ k -
        mrpValue ((Equiv.addRight (1 : ZMod 8)).permMatrix ℝ) permMatrix_mem_rowStochastic
          (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) r‖) atTop atTop := by
  obtain ⟨V₀, V₁, -, h⟩ := cycle_error_ge (n := 8) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) r
  exact ⟨V₀, V₁, h lt_three_fourths⟩
