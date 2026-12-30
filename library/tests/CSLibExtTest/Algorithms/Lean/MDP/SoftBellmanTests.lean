/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SoftBellman
import Mathlib.Tactic

/-!
# Tests for the soft Bellman optimality operator

* One state with rewards `r(a)`: the soft optimal value is `τ log ∑ π_ref(a) e^{r(a)/τ} / (1 - γ)`.
* Two states: the soft Bellman operator moves two value estimates closer by the factor `γ`.
* One state: as `τ → 0⁺`, the soft Bellman update tends to the largest action value among the
  actions that the reference policy charges.
-/

open Filter Topology Cslib.Algorithms.Lean.MarkovDecision Cslib.MachineLearning.KLRegularizedReward

namespace CSLibExtTest.Algorithms.Lean.MDP.SoftBellman

variable {A : Type*} [Fintype A]

/-- One state, rewards `r(a)`, and the only transition is to that state. -/
private def oneState (r : A → ℝ) : MDP Unit A ℝ := ⟨fun _ a => r a, fun _ _ _ => 1⟩

omit [Fintype A] in
private theorem oneState_stochastic (r : A → ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- With one state, the soft optimal value is `τ log ∑ π_ref(a) e^{r(a)/τ} / (1 - γ)`. -/
example (r : A → ℝ) (πref : Unit → PMF A) {γ τ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) :
    softOptimalValue (oneState r) γ τ πref (oneState_stochastic r) hγ0 hγ1 hτ =
      fun _ => τ * Real.log (∑ a, (πref () a).toReal * Real.exp (r a / τ)) / (1 - γ) := by
  set L := ∑ a, (πref () a).toReal * Real.exp (r a / τ)
  set c := τ * Real.log L / (1 - γ)
  have hL : 0 < L := partitionFunction_pos (fun z : Unit × A => r z.2) πref τ ()
  have h1γ : (1 - γ) ≠ 0 := by linarith
  refine ((softOptimalValue_spec (πref := πref) (oneState_stochastic r) hγ0 hγ1 hτ).2.1
    (fun _ => c) ?_).symm
  funext s
  have hZ : partitionFunction (qReward (oneState r) γ fun _ => c) πref τ s =
      Real.exp (γ * c / τ) * L := by
    simp only [partitionFunction, qReward, qValue, oneState, Finset.univ_unique,
      Finset.sum_singleton, one_mul, L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, ← Real.exp_add, add_div, add_comm (γ * c / τ)]
  simp only [softBellman, hZ]
  rw [Real.log_mul (Real.exp_pos _).ne' hL.ne', Real.log_exp, mul_add, mul_div_cancel₀ _ hτ.ne']
  simp only [c]
  field_simp
  ring

/-- With two states and one action, the soft Bellman operator brings two value estimates closer
by the factor `γ`. -/
example (M : MDP Bool Unit ℝ) (hM : M.Stochastic) (πref : Bool → PMF Unit) {γ τ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) (V W : Bool → ℝ) :
    dist (softBellman M γ τ πref V) (softBellman M γ τ πref W) ≤ γ * dist V W := by
  have h := ((softBellman_spec (πref := πref) hM hγ0 hγ1 hτ).2.2).dist_le_mul V W
  rwa [Real.coe_toNNReal γ hγ0] at h

/-- With one state, as `τ → 0⁺` the soft Bellman update of `V` tends to the largest action value
`r(a) + γ V` over the actions that the reference policy charges. -/
example (r : A → ℝ) (πref : Unit → PMF A) (γ : ℝ) (V : Unit → ℝ) :
    ∃ hne : (Finset.univ.filter fun a => πref () a ≠ 0).Nonempty,
      Tendsto (fun τ => softBellman (oneState r) γ τ πref V ()) (𝓝[>] 0)
        (𝓝 ((Finset.univ.filter fun a => πref () a ≠ 0).sup' hne
          fun a => r a + γ * V ())) := by
  obtain ⟨hne, h⟩ := tendsto_softBellman_nhdsGT_zero (oneState r) γ πref V ()
  refine ⟨hne, ?_⟩
  convert h using 3
  simp [qValue, oneState]

end CSLibExtTest.Algorithms.Lean.MDP.SoftBellman
