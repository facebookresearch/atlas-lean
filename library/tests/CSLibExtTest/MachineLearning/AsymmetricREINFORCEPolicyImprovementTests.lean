/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AsymmetricREINFORCEPolicyImprovement

/-!
# Tests for policy improvement by the limit policies of asymmetric REINFORCE

On three responses with rewards `2, 1, 0` and the behavior policy `μ = (1/100, 49/100, 1/2)`, of
expected reward `V^μ = 51/100`:

* At the baseline `V = 1/2`, the weights `μ(y)(r(y) - V)` are `3/200, 49/200, -1/4`, the threshold
  is `47/200`, and `T_V μ` is the Dirac policy at the second response: the expected reward rises
  strictly, from `51/100` to `1`, and the limit `1` is not optimal.
* At the baseline `V = -1`, below every reward, the limit is optimal, `max r = 2`.
* So the threshold `V₀` of the third part lies in `(-1, 1/2]`, strictly below `V^μ`.

Boundary and negative controls:

* With constant rewards the first part holds with equality.
* Without full support the third part fails: for the Dirac behavior policy at the response of
  reward `0` on two responses with rewards `1, 0`, the limit is never optimal, so no `V₀` exists.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.AsymmetricREINFORCEPolicyImprovementTests

open Convexity Finset Filter Topology
open Cslib.MachineLearning.AsymmetricREINFORCE

/-- The behavior policy `(1/100, 49/100, 1/2)` on three responses. -/
noncomputable def μ₃ : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 100, 49 / 100, 1 / 2]
  nonneg y := by fin_cases y <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    norm_num [Fin.sum_univ_three]

lemma μ₃_weights (y : Fin 3) : μ₃.weights y = ![1 / 100, 49 / 100, 1 / 2] y := by
  fin_cases y <;> simp [μ₃]

lemma μ₃_pos (y : Fin 3) : 0 < μ₃.weights y := by
  rw [μ₃_weights]
  fin_cases y <;> norm_num

/-- The rewards `2, 1, 0`. -/
noncomputable def r₃ : Fin 3 → ℝ := ![2, 1, 0]

lemma iSup_r₃ : ⨆ y, r₃ y = 2 := by
  refine le_antisymm (ciSup_le fun y => ?_) (le_ciSup (Set.finite_range r₃).bddAbove (0 : Fin 3))
  fin_cases y <;> norm_num [r₃]

lemma expectedReward_μ₃ : expectedReward r₃ μ₃ = 51 / 100 := by
  simp only [expectedReward, Fin.sum_univ_three, μ₃_weights, r₃]
  norm_num

lemma half_lt : (1 / 2 : ℝ) < expectedReward r₃ μ₃ := by
  rw [expectedReward_μ₃]
  norm_num

lemma neg_one_lt : (-1 : ℝ) < expectedReward r₃ μ₃ := by
  rw [expectedReward_μ₃]
  norm_num

lemma threshold_half : threshold μ₃ r₃ (1 / 2) half_lt = 47 / 200 := by
  refine (eq_threshold μ₃ r₃ half_lt ?_).symm
  rw [expectedReward_μ₃]
  simp only [Fin.sum_univ_three, μ₃_weights, r₃]
  norm_num

-- At `V = 1/2` the first response, the only maximizer, is not charged by `T_V μ`.
lemma not_optimal_half : ¬ ∃ y, r₃ y = ⨆ z, r₃ z ∧
    threshold μ₃ r₃ (1 / 2) half_lt < μ₃.weights y * (r₃ y - 1 / 2) := by
  rintro ⟨y, hy, hlt⟩
  rw [iSup_r₃] at hy
  rw [threshold_half] at hlt
  revert hy hlt
  fin_cases y <;> norm_num [r₃, μ₃_weights]

-- At `V = 1/2`, `T_V μ` is the Dirac policy at the second response, of expected reward `1`: a
-- strict improvement over `V^μ = 51/100`.
example : expectedReward r₃ (limitPolicy μ₃ r₃ (1 / 2) half_lt) = 1 := by
  have hw : ∀ y, (limitPolicy μ₃ r₃ (1 / 2) half_lt).weights y = ![0, 1, 0] y := by
    intro y
    rw [limitPolicy_weights, threshold_half, expectedReward_μ₃, μ₃_weights]
    fin_cases y <;> norm_num [r₃]
  simp only [expectedReward, Fin.sum_univ_three, hw]
  norm_num [r₃]

-- At `V = -1` the limit is optimal.
lemma optimal_neg_one : ∃ y, r₃ y = ⨆ z, r₃ z ∧
    threshold μ₃ r₃ (-1) neg_one_lt < μ₃.weights y * (r₃ y - -1) := by
  refine ⟨0, by rw [iSup_r₃]; rfl, ?_⟩
  rw [threshold_eq_zero μ₃ r₃ neg_one_lt fun y => by
    rw [μ₃_weights]; fin_cases y <;> norm_num [r₃]]
  rw [μ₃_weights]
  norm_num [r₃]

-- The threshold of the third part lies in `(-1, 1/2]`, strictly below `V^μ = 51/100`.
example (V₀ : ℝ) (hV₀ : ∀ (V' : ℝ) (hV' : V' < expectedReward r₃ μ₃) (Vinf : ℝ),
    Tendsto (fun n => expectedReward r₃ (iterateLimitPolicy μ₃ r₃ V' hV' n)) atTop (𝓝 Vinf) →
      (Vinf = ⨆ y, r₃ y ↔ V' < V₀)) : -1 < V₀ ∧ V₀ ≤ 1 / 2 := by
  obtain ⟨L₁, -, -, hL₁, -⟩ := exists_tendsto_iterateLimitPolicy μ₃ r₃ neg_one_lt
  obtain ⟨L₂, -, -, hL₂, -⟩ := exists_tendsto_iterateLimitPolicy μ₃ r₃ half_lt
  refine ⟨(hV₀ _ _ _ hL₁).1 ((eq_ciSup_iff_of_tendsto μ₃ r₃ neg_one_lt hL₁).2 optimal_neg_one),
    not_lt.1 fun h => not_optimal_half ?_⟩
  exact (eq_ciSup_iff_of_tendsto μ₃ r₃ half_lt hL₂).1 ((hV₀ _ _ _ hL₂).2 h)

-- The theorem applies to this example.
example : ∃ V₀ : ℝ, ∀ (V' : ℝ) (hV' : V' < expectedReward r₃ μ₃) (Vinf : ℝ),
    Tendsto (fun n => expectedReward r₃ (iterateLimitPolicy μ₃ r₃ V' hV' n)) atTop (𝓝 Vinf) →
      (Vinf = ⨆ y, r₃ y ↔ V' < V₀) :=
  (policy_improvement μ₃ r₃ μ₃_pos half_lt).2.2

-- Boundary: with constant rewards, the first part holds with equality.
example {Y : Type*} [Fintype Y] (μ : StdSimplex ℝ Y) {V : ℝ}
    (hV : V < expectedReward (fun _ => (1 : ℝ)) μ) :
    expectedReward (fun _ => (1 : ℝ)) (limitPolicy μ (fun _ => 1) V hV) =
      expectedReward (fun _ => (1 : ℝ)) μ := by
  simp [expectedReward, StdSimplex.total_of_fintype]

/-- The Dirac policy at the second of two responses. -/
noncomputable def dirac₁ : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![0, 1]
  nonneg y := by fin_cases y <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    norm_num [Fin.sum_univ_two]

lemma dirac₁_weights_zero : dirac₁.weights 0 = 0 := by
  simp [dirac₁]

/-- The rewards `1, 0`. -/
noncomputable def r₂ : Fin 2 → ℝ := ![1, 0]

-- Negative control: without full support the third part fails. The behavior policy charges only
-- the response of reward `0`, the limit is never the optimal reward `1`, and no `V₀` exists.
example : ¬ ∃ V₀ : ℝ, ∀ (V' : ℝ) (hV' : V' < expectedReward r₂ dirac₁) (Vinf : ℝ),
    Tendsto (fun n => expectedReward r₂ (iterateLimitPolicy dirac₁ r₂ V' hV' n)) atTop
      (𝓝 Vinf) → (Vinf = ⨆ y, r₂ y ↔ V' < V₀) := by
  have hsup : ⨆ y, r₂ y = 1 := by
    refine le_antisymm (ciSup_le fun y => ?_)
      (le_ciSup (Set.finite_range r₂).bddAbove (0 : Fin 2))
    fin_cases y <;> norm_num [r₂]
  refine not_exists_threshold_of_weights_eq_zero dirac₁ r₂ fun y hy => ?_
  rw [hsup] at hy
  rcases (show y = 0 ∨ y = 1 by fin_cases y <;> simp) with rfl | rfl
  · exact dirac₁_weights_zero
  · simp [r₂] at hy

end Cslib.MachineLearning.AsymmetricREINFORCEPolicyImprovementTests
