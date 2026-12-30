/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SoftQLambdaControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for soft Q(λ) in control

* With one state and one action, `γ = λ = α = 1/2`, reward `1` and `Q = 0`, one update maps the
  residual `1` to `2/3`, which is `1 - α (1 - η)` with `η = 1/3` (here `ε = 0`): the linear part of
  the bound of `norm_residual_softQLambdaUpdate_le` is attained.
* The `L¹` distance between two stochastic policies is at most `2`, so `ε = 2` is always allowed,
  and the condition of `softQLambdaUpdate_converges` then reads `2 λ γ < 1 - γ`.
* With a constant step `α` in `[0, 1]` such that `γ α ‖T Q_0 - Q_0‖ ≤ (1 - η) τ (1 - λγ)²`, and with
  `λ γ ε < 1 - γ`, the residual after `K` updates is at most `(1 - α (1 - η) / 2) ^ K` times the
  first one.
-/

open Finset Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftQLambda

open Simplex

/-! ### One state and one action -/

-- One state, one action, reward `1`.
private def M₁ : MDP Unit Unit ℝ where
  reward _ _ := 1
  prob _ _ _ := 1

private theorem M₁_stochastic : M₁.Stochastic := by
  constructor
  · intro s a s'
    simp [M₁]
  · intro s a
    simp [M₁]

-- With one action the soft value is the action value.
private theorem softValue_unit (τ : ℝ) (hτ : τ ≠ 0) (Q : Unit × Unit → ℝ) (y : Unit) :
    softValue τ Q y = Q (y, ()) := by
  simp [softValue, Real.logSumExp, Real.log_exp, mul_div_cancel₀ _ hτ]

-- The only policy.
private noncomputable def μ₁ : StochasticPolicy Unit Unit := StochasticPolicy.ofDet fun _ => ()

-- One update from `Q = 0`: the residual goes from `1` to `2/3`.
example : (softBellman M₁ (1 / 2) 1 (softQLambdaUpdate M₁ (1 / 2) (1 / 2) 1 μ₁ (1 / 2) 0) -
    softQLambdaUpdate M₁ (1 / 2) (1 / 2) 1 μ₁ (1 / 2) 0) ((), ()) = 2 / 3 ∧
    (softBellman M₁ (1 / 2) 1 0 - 0) ((), ()) = 1 ∧
    1 - (1 / 2 : ℝ) * (1 - (1 / 2) * (1 - 1 / 2 + 1 / 2 * 0) / (1 - 1 / 2 * (1 / 2))) = 2 / 3 := by
  -- The correction `X` solves `X = R + (1/4) P^μ X`, so `X = 4/3`.
  have hR : softBellman M₁ (1 / 2) 1 0 - 0 = fun _ => (1 : ℝ) := by
    funext p
    simp [softBellman, softValue_unit, M₁]
  set X := (1 - (1 / 2 * (1 / 2) : ℝ) • stateActionKernel M₁ μ₁)⁻¹ *ᵥ
    (softBellman M₁ (1 / 2) 1 0 - 0) with hX
  have hXeq := congrFun (correction_eq M₁_stochastic μ₁ (c := 1 / 2 * (1 / 2)) (by norm_num)
    (by norm_num) (softBellman M₁ (1 / 2) 1 0 - 0)) ((), ())
  rw [← hX] at hXeq
  have hK : (stateActionKernel M₁ μ₁ *ᵥ X) ((), ()) = X ((), ()) := by
    simp only [mulVec, dotProduct, stateActionKernel, M₁, μ₁, StochasticPolicy.ofDet_prob,
      Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    simp
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hK, hR] at hXeq
  have hX43 : X ((), ()) = 4 / 3 := by linarith
  have hQ' : softQLambdaUpdate M₁ (1 / 2) (1 / 2) 1 μ₁ (1 / 2) 0 = (1 / 2 : ℝ) • X := by
    simp [softQLambdaUpdate, hX]
  refine ⟨?_, by rw [hR], by norm_num⟩
  rw [hQ']
  simp only [Pi.sub_apply, softBellman, softValue_unit 1 one_ne_zero, Pi.smul_apply, smul_eq_mul,
    M₁, Finset.univ_unique, Finset.sum_singleton, hX43]
  norm_num

/-! ### Every behavior when `2 λ γ < 1 - γ` -/

-- The `L¹` distance between two stochastic policies is at most `2` at every state.
example {S A : Type*} [Fintype A] (μ π : StochasticPolicy S A) (y : S) :
    ∑ b, |μ.prob y b - π.prob y b| ≤ 2 := by
  calc ∑ b, |μ.prob y b - π.prob y b| ≤ ∑ b, (μ.prob y b + π.prob y b) :=
        sum_le_sum fun b _ => by
          rw [abs_le]
          constructor <;> linarith [μ.prob_nonneg y b, π.prob_nonneg y b]
    _ = 2 := by rw [sum_add_distrib, μ.sum_prob, π.sum_prob]; norm_num

-- With `ε = 2`, `η < 1` exactly when `2 λ γ < 1 - γ`; for `γ = 1/2` this is `λ < 1/2`.
example (lam : ℝ) (hlam1 : lam ≤ 1) :
    (1 / 2 : ℝ) * (1 - lam + lam * 2) / (1 - lam * (1 / 2)) < 1 ↔ lam < 1 / 2 := by
  rw [div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### A constant step -/

-- With a constant step `α`, `‖R_K‖ ≤ (1 - α (1 - η) / 2) ^ K ‖R_0‖`.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ lam τ ε α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hτ : 0 < τ) (μ : ℕ → StochasticPolicy S A)
    (Q : ℕ → S × A → ℝ) (hQ : ∀ k, Q (k + 1) = softQLambdaUpdate M γ lam τ (μ k) α (Q k))
    (hμ : ∀ k y, ∑ b, |(μ k).prob y b - (softPolicy τ (Q k)).prob y b| ≤ ε)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hcond : lam * γ * ε < 1 - γ)
    (hstep : γ * α * ‖softBellman M γ τ (Q 0) - Q 0‖ ≤
      (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) * τ * (1 - lam * γ) ^ 2) (K : ℕ) :
    ‖softBellman M γ τ (Q K) - Q K‖ ≤
      (1 - α * (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) / 2) ^ K *
        ‖softBellman M γ τ (Q 0) - Q 0‖ := by
  have h := ((softQLambdaUpdate_converges hM hγ0 hγ1 hlam0 hlam1 hτ μ (fun _ => α) Q hQ hμ
    (fun _ => hα0) (fun _ => hα1)).2.2 hcond fun _ => hstep).1 K
  simpa [prod_const, card_range] using h

end Cslib.Algorithms.Lean.MarkovDecision.SoftQLambda
