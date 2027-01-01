/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.QLambdaControl

/-!
# Tests for Q*(λ) control with a behavior close to greedy

With `γ = 1/2` and `λ = 1`:

* a behavior with greedy mass at least `3/4` (`δ = 1/4`, `√δ = 1/2`) gives `ρ = 7/8`,
  `β = 1/8` and `min(1 - γ, √δ) = 1/2`, so full steps satisfy
  `‖Q_k - Q*‖ ≤ (7/8)^k (2a + u/8 + e)` for bounds `a, u, e` of the start;
* a greedy behavior can double the distance to `Q*` in one step: one state, two actions with
  rewards `0` and `1`, `Q* = (1, 2)`, `Q = (3/2, 3/2)` and the behavior playing the greedy
  action with reward `0` give `D = (-3/2, -1/2)` and `Q + D = (0, 1)`; so even zero distance to
  greedy cannot improve the uniform one-step maximum-norm factor `2` for these parameters;
* without a condition on the behavior the iteration can fail: `2λγ = 1 > 1/2 = 1 - γ`, and
  in the two-state example one step from `Q* + E/4` multiplies the error by `-2`, the
  factor `(γ + λγ)/(1 - λγ) = 2` of the bound valid for every behavior.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.QLambdaControl

namespace CSLibExtTest.Algorithms.Lean.MDP.QLambdaControl

-- `√(1/4) = 1/2`.
private lemma sqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- With `γ = 1/2`, `λ = 1`, greedy mass at least `3/4` and full steps, the theorem's maximum-norm
error bound has geometric ratio `7/8`. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic)
    {Q D : ℕ → S × A → ℝ} {μ : ℕ → S → A → ℝ} (hμ0 : ∀ k y b, 0 ≤ μ k y b)
    (hμ1 : ∀ k y, ∑ b, μ k y b = 1)
    (hg : ∀ k y, 1 - 1 / 4 ≤ ∑ b ∈ univ.filter (fun b => Q k (y, b) = qMax (Q k) y), μ k y b)
    (hD : ∀ k p, D k p = qBellman M (1 / 2) (Q k) p - Q k p +
      1 * (1 / 2) * ∑ y, M.prob p.1 p.2 y * ∑ b, μ k y b * D k (y, b))
    (hQ : ∀ k p, Q (k + 1) p = Q k p + 1 * D k p) {a u e : ℝ} (ha0 : 0 ≤ a) (hu0 : 0 ≤ u)
    (he0 : 0 ≤ e) (ha : ∀ p, Q 0 p - qBellman M (1 / 2) (Q 0) p ≤ a)
    (hu : ∀ p, Q 0 p - optimalQ M (1 / 2) hM (by norm_num) (by norm_num) p ≤ u)
    (he : ∀ p, optimalQ M (1 / 2) hM (by norm_num) (by norm_num) p - Q 0 p ≤ e) (k : ℕ) :
    dist (Q k) (optimalQ M (1 / 2) hM (by norm_num) (by norm_num)) ≤
      (7 / 8) ^ k * (2 * a + u / 8 + e) := by
  have h := (qLambda_control_near_greedy hM (by norm_num) (by norm_num) (lam := 1)
    (δ := 1 / 4) zero_le_one le_rfl (by norm_num) (by rw [sqrt_quarter]; norm_num) hμ0 hμ1 hg
    (fun _ => zero_le_one) (fun _ => le_rfl) hD hQ).2.1 (by norm_num) a u e ha0 hu0 he0 ha hu he k
  rw [sqrt_quarter, prod_const, card_range] at h
  convert h using 1
  norm_num
  ring

/-- With `γ = 1/2` and `λ = 1` and the behavior of `qLambda_arbitrary_behavior`, one step from
`Q* + E/4` lands on `Q* - E/2`, and starts arbitrarily close to `Q*` leave the ball of radius
`1/2`. -/
example : ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic) (μ : Bool → Bool → ℝ)
    (E : Bool × Bool → ℝ), (∀ p, |E p| = 1) ∧
    (∀ D : Bool × Bool → ℝ, (∀ p, D p =
        qBellman M (1 / 2) (fun q => optimalQ M (1 / 2) hM (by norm_num) (by norm_num) q +
          1 / 4 * E q) p -
        (optimalQ M (1 / 2) hM (by norm_num) (by norm_num) p + 1 / 4 * E p) +
        1 * (1 / 2) * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D (y, b)) →
      ∀ p, optimalQ M (1 / 2) hM (by norm_num) (by norm_num) p + 1 / 4 * E p + D p =
        optimalQ M (1 / 2) hM (by norm_num) (by norm_num) p - 1 / 2 * E p) ∧
    ∀ (Q D : ℕ → Bool × Bool → ℝ) (c : ℝ), c ≠ 0 → |c| ≤ 1 / 2 →
      (∀ p, Q 0 p = optimalQ M (1 / 2) hM (by norm_num) (by norm_num) p + c * E p) →
      (∀ k p, D k p = qBellman M (1 / 2) (Q k) p - Q k p +
        1 * (1 / 2) * ∑ y, M.prob p.1 p.2 y * ∑ b, μ y b * D k (y, b)) →
      (∀ k p, Q (k + 1) p = Q k p + D k p) →
      ∃ k, 1 / 2 < dist (Q k) (optimalQ M (1 / 2) hM (by norm_num) (by norm_num)) := by
  obtain ⟨M, hM, μ, E, -, -, -, -, hE, hstep, hunst⟩ :=
    qLambda_arbitrary_behavior (γ := 1 / 2) (lam := 1) (by norm_num) (by norm_num) zero_le_one
      le_rfl
  refine ⟨M, hM, μ, E, hE, fun D hD p => ?_, hunst (by norm_num)⟩
  rw [(hstep (1 / 4) (by rw [abs_of_pos (by norm_num)]; norm_num)).2 D hD p]
  norm_num

/-- One state, two actions with rewards `0` (`false`) and `1` (`true`). -/
noncomputable def M1 : MDP Unit Bool ℝ := ⟨fun _ b => if b then 1 else 0, fun _ _ _ => 1⟩

theorem M1_stochastic : M1.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M1]⟩

theorem optimalQ_M1 : optimalQ M1 (1 / 2) M1_stochastic (by norm_num) (by norm_num) =
    fun p => if p.2 then 2 else 1 := by
  refine (eq_optimalQ_of_qBellman_eq M1_stochastic (by norm_num) (by norm_num)
    (funext fun p => ?_)).symm
  obtain ⟨u, b⟩ := p
  rw [qBellman_apply]
  have hmax : univ.sup' univ_nonempty (fun c : Bool => (fun p : Unit × Bool =>
      if p.2 then (2 : ℝ) else 1) ((), c)) = 2 :=
    le_antisymm (sup'_le _ _ fun c _ => by cases c <;> norm_num)
      (le_sup' (fun c : Bool => (fun p : Unit × Bool => if p.2 then (2 : ℝ) else 1) ((), c))
        (mem_univ true))
  simp only [M1, Fintype.univ_unit, sum_singleton, one_mul, hmax]
  cases b <;> norm_num

/-- With a greedy behavior, one full step from `Q = (3/2, 3/2)` doubles the distance to
`Q* = (1, 2)`: the factor `(γ + λγ)/(1 - λγ) = 2` for `γ = 1/2` and `λ = 1`. -/
example :
    (3 / 2 : ℝ) = qMax (fun _ : Unit × Bool => (3 / 2 : ℝ)) () ∧
    (∀ p : Unit × Bool, (if p.2 then (-1 / 2 : ℝ) else -3 / 2) =
      qBellman M1 (1 / 2) (fun _ => 3 / 2) p - 3 / 2 + 1 * (1 / 2) *
        ∑ y, M1.prob p.1 p.2 y * ∑ b : Bool, (if b then (0 : ℝ) else 1) *
          (if b then (-1 / 2 : ℝ) else -3 / 2)) ∧
    dist (fun _ : Unit × Bool => (3 / 2 : ℝ))
      (optimalQ M1 (1 / 2) M1_stochastic (by norm_num) (by norm_num)) = 1 / 2 ∧
    dist (fun p : Unit × Bool => 3 / 2 + if p.2 then (-1 / 2 : ℝ) else -3 / 2)
      (optimalQ M1 (1 / 2) M1_stochastic (by norm_num) (by norm_num)) = 1 := by
  rw [optimalQ_M1]
  have hq : qMax (fun _ : Unit × Bool => (3 / 2 : ℝ)) () = 3 / 2 :=
    le_antisymm (sup'_le _ _ fun _ _ => le_rfl) (le_sup' (fun _ => (3 / 2 : ℝ)) (mem_univ true))
  refine ⟨hq.symm, fun p => ?_, ?_, ?_⟩
  · obtain ⟨u, b⟩ := p
    rw [qBellman_apply]
    have hmax : univ.sup' univ_nonempty (fun c : Bool => (fun _ : Unit × Bool => (3 / 2 : ℝ))
        ((), c)) = 3 / 2 := hq
    simp only [M1, Fintype.univ_unit, sum_singleton, one_mul, hmax, Fintype.sum_bool]
    cases b <;> norm_num
  · apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun p => ?_
      obtain ⟨u, b⟩ := p
      cases b <;> norm_num [Real.dist_eq, abs_of_pos, abs_of_neg]
    · have h := dist_le_pi_dist (fun _ : Unit × Bool => (3 / 2 : ℝ))
        (fun p : Unit × Bool => if p.2 then (2 : ℝ) else 1) ((), true)
      norm_num [Real.dist_eq] at h
      linarith
  · apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun p => ?_
      obtain ⟨u, b⟩ := p
      cases b <;> norm_num [Real.dist_eq]
    · have h := dist_le_pi_dist
        (fun p : Unit × Bool => 3 / 2 + if p.2 then (-1 / 2 : ℝ) else -3 / 2)
        (fun p : Unit × Bool => if p.2 then (2 : ℝ) else 1) ((), true)
      norm_num [Real.dist_eq] at h
      linarith

end CSLibExtTest.Algorithms.Lean.MDP.QLambdaControl
