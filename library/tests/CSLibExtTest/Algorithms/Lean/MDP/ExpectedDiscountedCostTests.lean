/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ExpectedDiscountedCost
import Mathlib.Tactic

/-!
# Tests for the expected discounted cost of a stationary policy

* At $\gamma = 0$ the discounted cost of a path is its first cost.
* With one state, one action and cost $1$, the expected discounted cost is $1/(1 - \gamma)$.

The second example assumes $0 \le \gamma < 1$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ExpectedDiscountedCost

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision
  CSLibExt.Algorithms.Lean.MDP.ExpectedDiscountedCost MathlibExt.Probability.MarkovChainPath
  MathlibExt.DiscountedSum

/-- At $\gamma = 0$ the discounted cost of a path is its first cost. -/
example (c : Unit × Unit → ℝ) (ω : ℕ → Unit × Unit) :
    discountedValue 0 (fun t => c (ω t)) = c (ω 0) := by
  rw [discountedValue, tsum_eq_single 0 fun t ht => by simp [zero_pow ht]]
  simp

/-- The decision process with one state, one action and cost $1$. -/
def unitMDP : MDP Unit Unit ℝ := ⟨fun _ _ => 1, fun _ _ _ => 1⟩

/-- Its transition rows are stochastic. -/
theorem unitMDP_stochastic : unitMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [unitMDP]⟩

/-- With one state, one action and cost $1$, the expected discounted cost is $1/(1 - \gamma)$. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∫ ω, discountedValue γ (fun t => unitMDP.reward (ω t).1 (ω t).2)
        ∂(MarkovChainPathMeasure (Unit × Unit) (Measure.dirac ((), ()))
          (chainKernel unitMDP unitMDP_stochastic fun _ => ())) = 1 / (1 - γ) := by
  rw [← policyValue_eq_integral_discountedValue unitMDP_stochastic hγ0 hγ1 (fun _ => ()) ()]
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hV : policyBellman unitMDP γ (fun _ => ()) (fun _ => 1 / (1 - γ)) =
      fun _ => 1 / (1 - γ) := by
    funext s
    simp only [policyBellman, qValue, unitMDP, Finset.univ_unique, Finset.sum_singleton]
    field_simp
    ring
  rw [← eq_policyValue_of_policyBellman_eq unitMDP_stochastic hγ0 hγ1 _ hV]

end CSLibExtTest.Algorithms.Lean.MDP.ExpectedDiscountedCost
