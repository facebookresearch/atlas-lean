/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MCTSRegularizedPolicy

/-!
# Tests for Monte Carlo tree search as regularized policy optimization

* With equal action values $q(a) = c$, the normalizer is $c + \lambda$ and the regularized policy
  is the prior.
* Two actions with the uniform prior, $q = (0, 0)$ and $\lambda = 1$: the normalizer is $1$, and the
  policy $(1/2, 1/2)$ beats $(1/4, 3/4)$ for the regularized objective.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.MCTSRegularizedPolicy

open Finset Real Cslib.Algorithms.Lean.MarkovDecision.MCTSRegularizedPolicy

-- Equal action values: the normalizer `c + λ` and the prior as the policy.
example {A : Type*} [Fintype A] {lam : ℝ} (hlam : 0 < lam) {p : A → ℝ}
    (hsum : ∑ a, p a = 1) (c : ℝ) :
    (∀ a : A, (fun _ => c) a < c + lam) ∧
      ∑ a, lam * p a / (c + lam - (fun (_ : A) => c) a) = 1 ∧
      regularizedPolicy lam p (fun _ => c) (c + lam) = p := by
  have hne : lam ≠ 0 := hlam.ne'
  refine ⟨fun _ => by simp [hlam], ?_, ?_⟩
  · simp only [add_sub_cancel_left]
    rw [← hsum]
    exact sum_congr rfl fun a _ => by field_simp
  · funext a
    simp only [regularizedPolicy, add_sub_cancel_left]
    field_simp

-- The bounds hold for that normalizer.
example {A : Type*} [Fintype A] [Nonempty A] {lam : ℝ} (hlam : 0 < lam) {p : A → ℝ}
    (hp : ∀ a, 0 < p a) (hsum : ∑ a, p a = 1) (q : A → ℝ) {α : ℝ} (hα : ∀ a, q a < α)
    (hf : ∑ a, lam * p a / (α - q a) = 1) (b : A) : q b + lam * p b ≤ α :=
  ((exists_unique_normalizer hlam hp hsum q).2 α hα hf).1 b

private noncomputable def p2 : Bool → ℝ := fun _ => 1 / 2

private noncomputable def y2 : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4

-- Two actions, uniform prior, zero values, `λ = 1`: the normalizer is `1` and the policy is
-- uniform.
private theorem normalizer_two : ∑ b, (1 : ℝ) * p2 b / (1 - (fun _ => (0 : ℝ)) b) = 1 := by
  simp [p2]

private theorem policy_two : regularizedPolicy 1 p2 (fun _ => 0) 1 = p2 := by
  funext b
  simp [regularizedPolicy, p2]

example : objective 1 p2 (fun _ => 0) y2 < objective 1 p2 (fun _ => 0) p2 := by
  have h := ((regularizedPolicy_isMax (q := fun _ => 0) one_pos (fun _ => by norm_num [p2])
    (fun _ => by norm_num) normalizer_two).2.2 y2 (fun b => by cases b <;> norm_num [y2])
    (by simp [y2]; norm_num)).2
  rw [policy_two] at h
  refine h fun heq => ?_
  have := congrFun heq true
  norm_num [y2, p2] at this

end CSLibExtTest.Algorithms.Lean.MDP.MCTSRegularizedPolicy
