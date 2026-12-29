/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.ParetoOptimalPolicies

/-!
# Several rewards with a common KL penalty $\beta > 0$: tests

* One reward: the only Pareto-optimal policy is the tuned policy, and the reference is not
  Pareto-optimal when the reward is not constant on its support.
* Two answers, a uniform reference and the opposite rewards `(1, 0)` and `(0, 1)`: the weights
  `(1/2, 1/2)` give the reference itself, which is therefore Pareto-optimal.
-/

public section

namespace CSLibExtTest.MachineLearning.ParetoOptimalPoliciesTests

open MeasureTheory Cslib.MachineLearning.KLRegularizedReward
open Cslib.MachineLearning.ParetoOptimalPolicies

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- One reward: a policy is Pareto-optimal exactly when it is the tuned policy.
example (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X) (π : PMF Y) :
    IsParetoOptimal (fun (_ : Unit) δ ↦ promptObjective r πref β x δ) π ↔
      π = optimalPolicy r πref β x := by
  rw [(pareto_optimal_iff (fun (_ : Unit) ↦ r) πref hβ x π).1,
    (pareto_optimal_iff (fun (_ : Unit) ↦ r) πref hβ x π).2]
  constructor
  · rintro ⟨w, -, hw1, rfl⟩
    have h1 : w () = 1 := by simpa using hw1
    simp [h1]
  · rintro rfl
    exact ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, by simp⟩

-- One reward that is not constant on the support: the reference is not Pareto-optimal.
example (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    (hne : πref x ≠ optimalPolicy r πref β x) :
    ¬ IsParetoOptimal (fun (_ : Unit) δ ↦ promptObjective r πref β x δ) (πref x) := by
  rw [(pareto_optimal_iff (fun (_ : Unit) ↦ r) πref hβ x _).1,
    (pareto_optimal_iff (fun (_ : Unit) ↦ r) πref hβ x _).2]
  rintro ⟨w, -, hw1, h⟩
  have h1 : w () = 1 := by simpa using hw1
  exact hne (by simpa [h1] using h)

/-- The uniform reference on two answers. -/
noncomputable def uniform : Unit → PMF (Fin 2) := fun _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

/-- The opposite rewards `(1, 0)` and `(0, 1)`. -/
def rewards : Fin 2 → Unit × Fin 2 → ℝ := fun i p ↦ if i = p.2 then 1 else 0

-- The weights `(1/2, 1/2)` give the reference, so the reference is Pareto-optimal.
example {β : ℝ} (hβ : 0 < β) :
    optimalPolicy (fun p ↦ ∑ i, (fun _ ↦ (1 / 2 : ℝ)) i * rewards i p) uniform β () =
      uniform () ∧
    IsParetoOptimal (fun i δ ↦ promptObjective (rewards i) uniform β () δ) (uniform ()) := by
  have hconst : ∀ p : Unit × Fin 2, ∑ i, (fun _ ↦ (1 / 2 : ℝ)) i * rewards i p = 1 / 2 := by
    rintro ⟨-, y⟩
    fin_cases y <;> simp [rewards]
  have heq : optimalPolicy (fun p ↦ ∑ i, (fun _ ↦ (1 / 2 : ℝ)) i * rewards i p) uniform β () =
      uniform () := by
    ext y
    have h := optimalPolicy_toReal (fun p ↦ ∑ i, (fun _ ↦ (1 / 2 : ℝ)) i * rewards i p) uniform
      β () y
    have hZ : partitionFunction (fun p ↦ ∑ i, (fun _ ↦ (1 / 2 : ℝ)) i * rewards i p) uniform β () =
        Real.exp (1 / 2 / β) := by
      rw [partitionFunction]
      simp only [hconst]
      rw [← Finset.sum_mul, Fin.sum_univ_two]
      simp [uniform, PMF.ofFintype_apply]
      norm_num
    rw [hconst, hZ, mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one] at h
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 h
  refine ⟨heq, ?_⟩
  rw [(pareto_optimal_iff rewards uniform hβ () _).1,
    (pareto_optimal_iff rewards uniform hβ () _).2]
  exact ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by simp, heq.symm⟩

end CSLibExtTest.MachineLearning.ParetoOptimalPoliciesTests
