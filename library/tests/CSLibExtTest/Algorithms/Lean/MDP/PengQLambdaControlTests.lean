/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PengQLambdaControl

/-!
# Tests for Peng's Q(λ)

* For `λ = 0` the update is value iteration on action values, and the fixed point is `Q*`.
* For `λ = 1` the update evaluates the behavior: the fixed point is its action value.
* With one state, two actions with rewards `1` and `0`, the uniform behavior, `γ = λ = 1/2`, the
  fixed point is `(7/4, 3/4)`, `Q* = (2, 1)`, and `Q* - Q̄ = 1/4 = γ λ δ / (1 - γ)`: the bound of
  item 3 is attained.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PengQLambdaControl

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  StochasticPolicy Finset

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [Nonempty S]

/-- For `λ = 0` the target does not depend on the behavior: it is the optimality operator on
action values, and the fixed point is the optimal action value. -/
example {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : StochasticPolicy S A) (Q U : S → A → ℝ) (Qb : S → A → ℝ)
    (hQb : pengTarget M γ 0 μ Qb Qb = Qb) :
    pengTarget M γ 0 μ Q U = (fun x a => M.reward x a + γ * ∑ y, M.prob x a y *
      univ.sup' univ_nonempty (Q y)) ∧
    Qb = qValue M γ (optimalValue M γ hM hγ0 hγ1) := by
  refine ⟨funext fun x => funext fun a => by simp [pengTarget], ?_⟩
  have h := (pengQLambda_fixed_behavior hM hγ0 hγ1 le_rfl zero_le_one μ).2.2 Qb hQb
  funext x a
  have := h.2.2.2 x a
  simp only [mul_zero, zero_mul, zero_div] at this
  linarith [this.1, this.2]

/-- For `λ = 1` the fixed point is the action value of the behavior. -/
example {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : StochasticPolicy S A) (Qb : S → A → ℝ) (hQb : pengTarget M γ 1 μ Qb Qb = Qb) :
    Qb = stochQValue hM hγ0 hγ1 μ := by
  have h := (pengQLambda_fixed_behavior hM hγ0 hγ1 zero_le_one le_rfl μ).2.2 Qb hQb
  obtain ⟨π, hπ⟩ : ∃ π : S → A, ∀ x b, Qb x b ≤ Qb x (π x) := by
    choose π hπ using fun x => Finite.exists_max (Qb x)
    exact ⟨π, hπ⟩
  have heq := (h.1 π).2 hπ
  rw [← heq]
  have hprob : ∀ s a, (mix (1 - 1) (sub_nonneg.2 le_rfl) (sub_le_self 1 zero_le_one) μ
      (ofDet π)).prob s a = μ.prob s a := fun s a => by
    rw [mix_prob]; ring
  have hV : stochValue M γ hM hγ0 hγ1 μ = stochValue M γ hM hγ0 hγ1
      (mix (1 - 1) (sub_nonneg.2 le_rfl) (sub_le_self 1 zero_le_one) μ (ofDet π)) :=
    eq_stochValue hM hγ0 hγ1 _ fun s => by
      simp only [hprob]
      exact stochValue_eq hM hγ0 hγ1 μ s
  funext x a
  simp only [stochQValue, hV]

-- The process with one state and two actions, with rewards `1` and `0`.
private noncomputable def exM : MDP Unit Bool ℝ where
  reward _ b := if b then 1 else 0
  prob _ _ _ := 1

private theorem exM_stochastic : exM.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [exM]⟩

-- The uniform behavior.
private noncomputable def exμ : StochasticPolicy Unit Bool :=
  mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => true) (ofDet fun _ => false)

private theorem exμ_prob (b : Bool) : exμ.prob () b = 1 / 2 := by
  cases b <;> norm_num [exμ, mix_prob, ofDet_prob]

-- The fixed point `(7/4, 3/4)`.
private noncomputable def exQb : Unit → Bool → ℝ := fun _ b => if b then 7 / 4 else 3 / 4

private theorem sup_bool (f : Bool → ℝ) : univ.sup' univ_nonempty f = max (f true) (f false) := by
  apply le_antisymm
  · exact sup'_le _ _ fun b _ => by cases b <;> simp
  · exact max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _))

/-- With one state, rewards `1` and `0`, the uniform behavior and `γ = λ = 1/2`, the fixed point
is `(7/4, 3/4)`, the optimal action value is `(2, 1)`, and their difference `1/4` equals the bound
`γ λ δ / (1 - γ)` of item 3. -/
example :
    pengTarget exM (1 / 2) (1 / 2) exμ exQb exQb = exQb ∧
      ∀ b, qValue exM (1 / 2) (optimalValue exM (1 / 2) exM_stochastic (by norm_num)
          (by norm_num)) () b - exQb () b =
        1 / 2 * (1 / 2) * (univ.sup' univ_nonempty fun x =>
          optimalValue exM (1 / 2) exM_stochastic (by norm_num) (by norm_num) x -
            ∑ b, exμ.prob x b * qValue exM (1 / 2)
              (optimalValue exM (1 / 2) exM_stochastic (by norm_num) (by norm_num)) x b) /
          (1 - 1 / 2) := by
  have hV : optimalValue exM (1 / 2) exM_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
    refine (eq_optimalValue_of_bellman_eq exM_stochastic (by norm_num) (by norm_num) ?_).symm
    funext x
    simp only [bellman, qValue, exM, sup_bool]
    norm_num
  refine ⟨funext fun x => funext fun a => ?_, fun b => ?_⟩
  · cases a <;> simp [pengTarget, exM, exQb, exμ_prob] <;> norm_num
  · rw [hV]
    cases b <;> simp [qValue, exM, exQb, exμ_prob] <;> norm_num

end CSLibExtTest.Algorithms.Lean.MDP.PengQLambdaControl
