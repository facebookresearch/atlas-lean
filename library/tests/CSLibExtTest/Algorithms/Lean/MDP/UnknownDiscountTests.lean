/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.UnknownDiscount
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# An agent that does not know its discount factor: tests

* One factor of weight `1`: the value is the discounted value with that factor, and for a positive
  factor the factor of the next step is constant.
* The first choice, `1` now or `3/2` one step later, with the factors `1/2` and `9/10`: the best
  value `21/20` against the weighted sum `47/40` of the optimal values.
* The factors `0` and `1/2`: the factor of the next step is `1/4` and then `1/2`.
* The factors `1/2` and `9/10`: the factor of the next step increases strictly to `9/10`.
* The recurring choice, `1` now or `5/2` one step later, with the factors `1/10` and `9/10`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UnknownDiscountTests

open Filter Topology Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
  Cslib.Algorithms.Lean.MarkovDecision.UnknownDiscount

/-! ### One factor only -/

-- With one factor of weight `1` the value is the discounted value with that factor.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
    (M : MDP S A ℝ) (hM : M.Stochastic) (π : HistoryPolicy available) (s₀ : S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    mixtureValue M hM π s₀ (fun _ : Fin 1 => 1) (fun _ => γ) = discountedValue M hM π s₀ γ := by
  rw [(summable_and_mixtureValue_eq M hM π s₀ _ _ (fun _ => hγ0) (fun _ => hγ1)).2]
  simp

-- With one positive factor of weight `1` the factor of the next step is that factor.
example {γ : ℝ} (hγ : 0 < γ) (t : ℕ) :
    mixtureDiscount (fun _ : Fin 1 => 1) (fun _ => γ) (t + 1) /
      mixtureDiscount (fun _ : Fin 1 => 1) (fun _ => γ) t = γ := by
  rw [((mixtureDiscount_patience (fun _ => one_pos) (fun _ => hγ.le) ⟨0, hγ⟩).1 t).1]
  simp only [mixtureDiscount, Finset.univ_unique, Finset.sum_singleton, one_mul]
  field_simp

/-! ### The first choice -/

-- The best value `21/20` and the weighted sum `47/40` of the optimal values.
example : (∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      mixtureValue (choiceProblem (3 / 2)) (choiceProblem_stochastic _) π 0
        (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] < 47 / 40) := fun π =>
  ((mixtureValue_choiceProblem).1 π).trans_lt (by norm_num)

/-! ### A factor `0` -/

-- The weights of the factors `0` and `1/2`, each `1/2`.
private theorem hw0 : ∀ i : Fin 2, 0 < (fun _ : Fin 2 => (1 / 2 : ℝ)) i := fun _ => by norm_num

-- The factors `0` and `1/2` are nonnegative.
private theorem hγ0 : ∀ i : Fin 2, 0 ≤ (![0, 1 / 2] : Fin 2 → ℝ) i := fun i => by
  fin_cases i <;> norm_num

-- With the factors `0` and `1/2`, the factor of the next step is `1/4` and then `1/2`.
example : mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![0, 1 / 2] 1 /
      mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![0, 1 / 2] 0 = 1 / 4 ∧
    mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![0, 1 / 2] 2 /
      mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![0, 1 / 2] 1 = 1 / 2 := by
  simp [mixtureDiscount, Fin.sum_univ_two]
  norm_num

-- With the factors `0` and `1/2`, the factor of the next step tends to `1/2`.
example : Tendsto (fun t => mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![0, 1 / 2] (t + 1) /
    mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![0, 1 / 2] t) atTop (𝓝 (1 / 2)) := by
  have h := (mixtureDiscount_patience hw0 hγ0 ⟨1, by norm_num⟩).2.2.2.2.1
  have hmax : Finset.univ.sup' Finset.univ_nonempty (![0, 1 / 2] : Fin 2 → ℝ) = 1 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num)
      (Finset.le_sup' (![0, 1 / 2] : Fin 2 → ℝ) (Finset.mem_univ 1))
  rwa [hmax] at h

/-! ### The factors `1/2` and `9/10` -/

-- The factors `1/2` and `9/10` are nonnegative.
private theorem hγ1 : ∀ i : Fin 2, 0 ≤ (![1 / 2, 9 / 10] : Fin 2 → ℝ) i := fun i => by
  fin_cases i <;> norm_num

-- With the factors `1/2` and `9/10`, the factor of the next step increases strictly to `9/10`.
example : StrictMono (fun t => mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] (t + 1) /
      mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] t) ∧
    Tendsto (fun t => mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] (t + 1) /
      mixtureDiscount (fun _ : Fin 2 => 1 / 2) ![1 / 2, 9 / 10] t) atTop (𝓝 (9 / 10)) := by
  obtain ⟨-, -, -, hstrict, hlim, -⟩ := mixtureDiscount_patience hw0 hγ1 ⟨0, by norm_num⟩
  have hmax : Finset.univ.sup' Finset.univ_nonempty (![1 / 2, 9 / 10] : Fin 2 → ℝ) = 9 / 10 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num)
      (Finset.le_sup' (![1 / 2, 9 / 10] : Fin 2 → ℝ) (Finset.mem_univ 1))
  rw [hmax] at hlim
  exact ⟨hstrict ⟨0, 1, by norm_num, by norm_num, by norm_num⟩, hlim⟩

/-! ### The recurring choice -/

-- The plan that takes `1` once and then waits beats the stationary policy that always waits.
example : mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) (ofStationary fun _ => 1)
      0 (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] <
    mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) smallThenLarge 0
      (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] :=
  (mixtureValue_waitProblem.2.2.2 (fun _ => PMF.pure 1) _ fun _ _ => rfl).2

-- The stationary policy that takes each action with probability `1/2`.
private noncomputable def halfWait : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set (Fin 2))) where
  actionLaw _ _ := PMF.uniformFintype (Fin 2)
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- The stationary policy that waits with probability `1/2` does no better than `11375/1881`.
example : mixtureValue (waitProblem (5 / 2)) (waitProblem_stochastic _) halfWait 0
      (fun _ : Fin 2 => 1 / 2) ![1 / 10, 9 / 10] ≤ 11375 / 1881 :=
  (mixtureValue_waitProblem.2.2.2 (fun _ => PMF.uniformFintype (Fin 2)) _ fun _ _ => rfl).1

end CSLibExtTest.Algorithms.Lean.MDP.UnknownDiscountTests
