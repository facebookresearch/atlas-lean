/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.TransformedBellman

/-!
# Tests for the transformed Bellman operator

* With `h` and `g` the identity, the transformed operator is the Bellman optimality operator
  `qBellman` for stochastic transitions, and the contraction statement gives the constant `|γ|`.
* The map `kink`, `x ↦ 2x` for `x ≥ 0` and `x ↦ x` for `x < 0`, is a continuous bijection of `ℝ`
  that is not affine, with inverse `kinkInv`. For every deterministic process, `kink ∘ Q*` is a
  fixed point of the transformed operator.
* The exponential map has the logarithm as a left inverse but is not onto. For every deterministic
  process, `exp ∘ Q*` is still the only fixed point of the transformed operator.
* For the stochastic three-state process with `γ = 1/2` in which state `0` moves to two absorbing
  states of optimal values `2` and `-2`, `kink ∘ Q*` is not a fixed point: at state `0` the
  transformed operator gives `(kink 1 + kink (-1)) / 2 = 1/2`, while `kink (Q*(0)) = kink 0 = 0`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.TransformedBellman

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (γ : ℝ)

example (hM : M.Stochastic) (Q : S × A → ℝ) :
    transformedQBellman M γ id id Q = qBellman M γ Q := by
  funext ⟨s, a⟩
  change ∑ s', M.prob s a s' * (M.reward s a + γ * qMax Q s') =
    M.reward s a + γ * ∑ s', M.prob s a s' * qMax Q s'
  rw [Finset.sum_congr rfl fun s' _ => show M.prob s a s' * (M.reward s a + γ * qMax Q s') =
      M.reward s a * M.prob s a s' + γ * (M.prob s a s' * qMax Q s') by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.2 s a, mul_one]

example (hM : M.Stochastic) :
    LipschitzWith (Real.nnabs γ * 1 * 1) (transformedQBellman M γ id id) :=
  (lipschitzWith_transformedQBellman hM γ LipschitzWith.id LipschitzWith.id).1

/-- A continuous bijection of the real line that is not affine: `2x` for `x ≥ 0`, `x` otherwise. -/
noncomputable def kink (x : ℝ) : ℝ := if 0 ≤ x then 2 * x else x

/-- The inverse of `kink`. -/
noncomputable def kinkInv (y : ℝ) : ℝ := if 0 ≤ y then y / 2 else y

theorem kinkInv_kink (x : ℝ) : kinkInv (kink x) = x := by
  unfold kink kinkInv
  split_ifs <;> linarith

example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ν : S → A → S)
    (hν : ∀ s a, M.prob s a (ν s a) = 1) :
    transformedQBellman M γ kink kinkInv (kink ∘ optimalQ M γ hM hγ0 hγ1) =
      kink ∘ optimalQ M γ hM hγ0 hγ1 :=
  (((transformedQBellman_deterministic hM hγ0 hγ1 _ _ hν).2 kinkInv_kink).1 _).2 rfl

/-- The exponential has a left inverse but is not onto; `exp ∘ Q*` is still the only fixed point. -/
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ν : S → A → S)
    (hν : ∀ s a, M.prob s a (ν s a) = 1) (Q : S × A → ℝ)
    (hQ : transformedQBellman M γ Real.exp Real.log Q = Q) :
    Q = Real.exp ∘ optimalQ M γ hM hγ0 hγ1 :=
  (((transformedQBellman_deterministic hM hγ0 hγ1 _ _ hν).2 Real.log_exp).1 Q).1 hQ

example : transformedQBellman (twoPointMDP (1 / 2) (1 / 2) 1 (-1)) (1 / 2) kink kinkInv
      (kink ∘ optimalQ (twoPointMDP (1 / 2) (1 / 2) 1 (-1)) (1 / 2)
        (twoPointMDP_stochastic _ (by norm_num) (by norm_num) _ _) (by norm_num) (by norm_num)) ≠
    kink ∘ optimalQ (twoPointMDP (1 / 2) (1 / 2) 1 (-1)) (1 / 2)
      (twoPointMDP_stochastic _ (by norm_num) (by norm_num) _ _) (by norm_num) (by norm_num) := by
  intro H
  have e := congrFun H (0, ())
  rw [optimalQ_twoPointMDP (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at e
  simp only [transformedQBellman, qMax_unique, Function.comp_apply, kinkInv_kink,
    Fin.sum_univ_three, twoPointMDP] at e
  norm_num [kink] at e

end CSLibExtTest.Algorithms.Lean.MDP.TransformedBellman
