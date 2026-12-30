/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ForwardBackwardRepresentation

/-!
# Tests for greedy policies of approximate action values and forward–backward representations

* The bound `(δ₁ + δ₂) / (1 - γ)` is attained: one state, two actions with rewards `0` and `2`,
  the policy that takes the first action, and the constant approximation `1` of its action values
  `0` and `2`, with `δ₁ = δ₂ = 1`.
* The theorem contains the bound `2 γ δ / (1 - γ)` for a policy greedy for an approximation `J`
  of its own value with `|J - V^π| ≤ δ`: take `Q̂ = r + γ P J`, with `δ₁ = δ₂ = γ δ`.
* The exact forward–backward representation of a one-state process with two actions gives, for the
  reward `1` on the second action and for the reward `1` on the first action, policies that take
  the second and the first action respectively.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ForwardBackwardRepresentation

open Cslib.Algorithms.Lean.MarkovDecision

/-- Main's bound for a policy greedy for an approximation of its own value follows. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → A} {J : S → ℝ} {δ : ℝ}
    (hJ : ∀ s, |J s - policyValue M γ hM hγ0 hγ1 μ s| ≤ δ)
    (hμ : policyBellman M γ μ J = bellman M γ J) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 μ s ≤ 2 * γ * δ / (1 - γ) := by
  have hQ := fun s a => abs_le.1 (abs_qValue_sub_le hM hγ0 hJ s a)
  refine ((optimalValue_sub_policyValue_le_of_greedy_qValue hM hγ0 hγ1
    (Q := fun p => qValue M γ J p.1 p.2) (δ₁ := γ * δ) (δ₂ := γ * δ)
    (fun s a => by linarith [(hQ s a).1]) (fun s => (hQ s (μ s)).2) (fun s a => ?_) s).2).trans_eq
    (by ring)
  change qValue M γ J s a ≤ policyBellman M γ μ J s
  rw [hμ]
  exact Finset.le_sup' (qValue M γ J s) (Finset.mem_univ a)

/-- One state, two actions with rewards `r false` and `r true`. -/
noncomputable def oneState (r : Bool → ℝ) : MDP Unit Bool ℝ := ⟨fun _ b => r b, fun _ _ _ => 1⟩

theorem oneState_stochastic (r : Bool → ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- The value of a policy of the one-state process is its reward divided by `1 - γ`. -/
theorem policyValue_oneState (r : Bool → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : Unit → Bool) :
    policyValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 π () = r (π ()) / (1 - γ) := by
  have h1γ : (1 - γ) ≠ 0 := (sub_pos.2 hγ1).ne'
  have h := eq_policyValue_of_policyBellman_eq (oneState_stochastic r) hγ0 hγ1 π
    (V := fun _ => r (π ()) / (1 - γ)) (funext fun s => by
      change r (π s) + γ * ∑ _s' : Unit, 1 * (r (π ()) / (1 - γ)) = r (π ()) / (1 - γ)
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      field_simp
      ring)
  rw [← h]

/-- The bound is attained. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let M := oneState fun b => if b then 2 else 0
    let hM := oneState_stochastic fun b => if b then 2 else 0
    (∀ s a, -1 ≤ (1 : ℝ) - qValue M γ (policyValue M γ hM hγ0 hγ1 fun _ => false) s a ∧
      (1 : ℝ) - qValue M γ (policyValue M γ hM hγ0 hγ1 fun _ => false) s a ≤ 1) ∧
    optimalValue M γ hM hγ0 hγ1 () - policyValue M γ hM hγ0 hγ1 (fun _ => false) () =
      (1 + 1) / (1 - γ) := by
  intro M hM
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hV : ∀ s, policyValue M γ hM hγ0 hγ1 (fun _ => false) s = 0 := fun s => by
    rw [policyValue_oneState]
    simp
  have hVt : policyValue M γ hM hγ0 hγ1 (fun _ => true) () = 2 / (1 - γ) := by
    rw [policyValue_oneState]
    simp
  have hQ : ∀ s a, qValue M γ (policyValue M γ hM hγ0 hγ1 fun _ => false) s a =
      if a then 2 else 0 := fun s a => by
    change (if a then (2 : ℝ) else 0) +
      γ * ∑ s' : Unit, 1 * policyValue M γ hM hγ0 hγ1 (fun _ => false) s' = _
    simp only [hV, mul_zero, Finset.sum_const_zero, add_zero]
  -- the optimal value is that of the policy taking the second action
  have hopt : optimalValue M γ hM hγ0 hγ1 () = 2 / (1 - γ) := by
    refine le_antisymm ?_ (hVt ▸ policyValue_le_optimalValue hM hγ0 hγ1 _ ())
    have hx : 2 / (1 - γ) = 2 + γ * (2 / (1 - γ)) := by field_simp; ring
    have hfix : bellman M γ (fun _ => 2 / (1 - γ)) = fun _ => 2 / (1 - γ) := funext fun s => by
      refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) ?_
      · change (if b then (2 : ℝ) else 0) + γ * ∑ _s' : Unit, 1 * (2 / (1 - γ)) ≤ 2 / (1 - γ)
        simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
        cases b <;> norm_num <;> linarith [hx]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
        change 2 / (1 - γ) ≤ (if true then (2 : ℝ) else 0) + γ * ∑ _s' : Unit, 1 * (2 / (1 - γ))
        simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
        norm_num
        linarith [hx]
    rw [← eq_optimalValue_of_bellman_eq hM hγ0 hγ1 hfix]
  refine ⟨fun s a => ?_, by rw [hopt, hV]; ring⟩
  rw [hQ]
  cases a <;> norm_num

/-- An exact representation picks the optimal action for two rewards with different optimal
actions. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (B : Unit × Bool → EuclideanSpace ℝ (Unit × Bool))
      (π : EuclideanSpace ℝ (Unit × Bool) → Unit → Bool),
      π (∑ q, (oneState fun b => if b then 1 else 0).reward q.1 q.2 • B q) () = true ∧
        π (∑ q, (oneState fun b => if b then 0 else 1).reward q.1 q.2 • B q) () = false := by
  set r₁ : Bool → ℝ := fun b => if b then 1 else 0
  set r₂ : Bool → ℝ := fun b => if b then 0 else 1
  obtain ⟨F, B, π, -, -, hopt⟩ := (forwardBackward_spec (E := ℝ) (oneState_stochastic r₁) hγ0
    hγ1).2.2
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  -- an optimal policy takes an action of largest reward
  have hbest : ∀ (r : Bool → ℝ) (b : Bool), r (!b) < r b → ∀ π' : Unit → Bool,
      policyValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 π' =
        optimalValue (oneState r) γ (oneState_stochastic r) hγ0 hγ1 → π' () = b := by
    intro r b hb π' h
    by_contra hne
    have h1 := policyValue_le_optimalValue (oneState_stochastic r) hγ0 hγ1 (fun _ => b) ()
    rw [← h, policyValue_oneState, policyValue_oneState] at h1
    have hπ' : π' () = !b := by cases b <;> simpa using hne
    rw [hπ'] at h1
    have := (div_le_div_iff_of_pos_right h1γ).1 h1
    linarith
  refine ⟨B, π, hbest r₁ true (by simp [r₁]) _ (hopt _ (oneState_stochastic r₁) rfl),
    hbest r₂ false (by simp [r₂]) _ (hopt _ (oneState_stochastic r₂) rfl)⟩

end CSLibExtTest.Algorithms.Lean.MDP.ForwardBackwardRepresentation
