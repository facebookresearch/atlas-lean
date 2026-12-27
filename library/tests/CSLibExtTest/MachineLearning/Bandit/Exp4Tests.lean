/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp4

/-!
# Exp4 tests

Checks of Exp4 on concrete inputs and edge cases: at every history its probabilities form a
probability distribution on the arms and each is at least `γ / K`; with one expert it plays the
expert's advice mixed with the uniform distribution, whatever the history; and on two arms with
two experts, each always recommending one arm, it plays both arms with probability `1 / 2` in the
first round, and in the second round favours the arm whose expert gained the reward observed in
the first round.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp4

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- At every history, the probabilities of Exp4 sum to `1` and each is at least `γ / K`. -/
example (γ : Set.Ioc (0 : ℝ) 1) (ξ : ℕ → Fin 3 → PMF (Fin 4)) (t : ℕ) (h : Fin t → Fin 4 × ℝ) :
    ∑ j, (exp4 γ ξ t h j).toReal = 1 ∧
      ∀ j, (γ : ℝ) / ((4 : ℕ) : ℝ) ≤ (exp4 γ ξ t h j).toReal := by
  refine ⟨?_, fun j ↦ ?_⟩
  · simp_rw [exp4_apply_toReal]
    exact sum_exp4Prob _ _ _
  · rw [exp4_apply_toReal]
    exact exp4Prob_ge γ.2.2 _ _ j

/-- With one expert, the probability of an arm is `1 - γ` times the expert's advice plus `γ / K`,
whatever the estimated cumulative reward. -/
theorem exp4Prob_one_expert {K : ℕ} (γ : ℝ) (ζ : Fin 1 → PMF (Fin K)) (S : Fin 1 → ℝ)
    (j : Fin K) : exp4Prob γ ζ S j = (1 - γ) * (ζ 0 j).toReal + γ / K := by
  simp [exp4Prob]

/-- With one expert, Exp4 plays the expert's advice of the round mixed with the uniform
distribution, at every history. -/
example {K : ℕ} [NeZero K] (γ : Set.Ioc (0 : ℝ) 1) (ξ : ℕ → Fin 1 → PMF (Fin K)) (t : ℕ)
    (h : Fin t → Fin K × ℝ) (j : Fin K) :
    (exp4 γ ξ t h j).toReal = (1 - γ) * (ξ t 0 j).toReal + γ / K := by
  rw [exp4_apply_toReal, exp4Prob_one_expert]

/- Two experts on two arms: expert `i` always recommends arm `i`. -/
private noncomputable abbrev pureExperts : ℕ → Fin 2 → PMF (Fin 2) := fun _ i ↦ PMF.pure i

private theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/- With equal estimates, as in the first round, both arms get probability `1 / 2`. -/
private theorem prob_pureExperts_zero (j : Fin 2) :
    exp4Prob (1 / 2) (pureExperts 0) 0 j = 1 / 2 := by
  fin_cases j <;> simp [exp4Prob, Fin.sum_univ_two, PMF.pure_apply] <;> norm_num

/-- In the first round, Exp4 with these experts and `γ = 1 / 2` plays each arm with probability
`1 / 2`. -/
example (h : Fin 0 → Fin 2 × ℝ) (j : Fin 2) :
    (exp4 ⟨1 / 2, half_mem⟩ pureExperts 0 h j).toReal = 1 / 2 := by
  rw [exp4_apply_toReal, exp4Est_zero]
  exact prob_pureExperts_zero j

/- After the first round, in which arm `a` paid `1`, the expert recommending `a` has estimated
reward `2` and the other `0`. -/
private theorem est_pureExperts_one (a : Fin 2) :
    exp4Est (1 / 2) pureExperts 1 ![(a, 1)] = fun i ↦ if i = a then 2 else 0 := by
  funext i
  have hp := prob_pureExperts_zero a
  have hl : ![(a, (1 : ℝ))] (Fin.last 0) = (a, 1) := rfl
  simp only [exp4Est, Pi.zero_apply, zero_add, hl]
  rw [hp]
  fin_cases i <;> fin_cases a <;> simp [PMF.pure_apply]

/-- In the second round, the probability of arm `0` depends on the first round: it is
`(1 / 2) e^{1/2} / (e^{1/2} + 1) + 1 / 4` after arm `0` paid `1`, and
`(1 / 2) / (1 + e^{1/2}) + 1 / 4` after arm `1` paid `1`, so it is larger in the first case. -/
example :
    (exp4 ⟨1 / 2, half_mem⟩ pureExperts 1 ![((0 : Fin 2), 1)] 0).toReal =
        1 / 2 * (Real.exp (1 / 2) / (Real.exp (1 / 2) + 1)) + 1 / 4 ∧
      (exp4 ⟨1 / 2, half_mem⟩ pureExperts 1 ![((1 : Fin 2), 1)] 0).toReal =
        1 / 2 * (1 / (1 + Real.exp (1 / 2))) + 1 / 4 ∧
      (exp4 ⟨1 / 2, half_mem⟩ pureExperts 1 ![((1 : Fin 2), 1)] 0).toReal <
        (exp4 ⟨1 / 2, half_mem⟩ pureExperts 1 ![((0 : Fin 2), 1)] 0).toReal := by
  have h0 : (exp4 ⟨1 / 2, half_mem⟩ pureExperts 1 ![((0 : Fin 2), 1)] 0).toReal =
      1 / 2 * (Real.exp (1 / 2) / (Real.exp (1 / 2) + 1)) + 1 / 4 := by
    rw [exp4_apply_toReal, est_pureExperts_one]
    simp [exp4Prob, Fin.sum_univ_two, PMF.pure_apply]
    norm_num
  have h1 : (exp4 ⟨1 / 2, half_mem⟩ pureExperts 1 ![((1 : Fin 2), 1)] 0).toReal =
      1 / 2 * (1 / (1 + Real.exp (1 / 2))) + 1 / 4 := by
    rw [exp4_apply_toReal, est_pureExperts_one]
    simp [exp4Prob, Fin.sum_univ_two, PMF.pure_apply]
    norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  have he : 1 < Real.exp (1 / 2) := by
    have := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
    linarith
  have hpos : 0 < 1 + Real.exp (1 / 2) := by positivity
  rw [add_comm (Real.exp (1 / 2)) 1]
  have : 1 / (1 + Real.exp (1 / 2)) < Real.exp (1 / 2) / (1 + Real.exp (1 / 2)) :=
    div_lt_div_of_pos_right he hpos
  linarith

end CSLibExtTest.MachineLearning.Bandit.Exp4
