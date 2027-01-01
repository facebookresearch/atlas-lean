/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RegularizedNaturalPolicyGradient

/-!
# Tests for the KL-regularized natural policy gradient

Every hypothesis of the theorems is proved for these examples. The process has 1 state and the
actions `true` (reward 1) and `false` (reward 0), the discount is 1/2, the temperature 1 and the
reference uniform.

* From the logits 0, a shift by a function of the state keeps the start policy and gives the
  start condition; with the step 1/4 the gap to the soft optimal value is at most
  $(3/4)^t C$ for an explicit $C$.
* The regularized values increase along the run with the step 1/4.
* At the largest step 1/2 the exponent of $\pi_t$ in a step is 0 and a step gives
  $\pi_{\mathrm{ref}}(a) e^{Q^{\pi_t}_\tau(a)}/Z$, also where $\pi_t$ would vanish; the run is soft
  policy iteration.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RegularizedNaturalPolicyGradient

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.RegularizedNaturalPolicyGradient
open StochasticPolicy Cslib.MachineLearning.KLRegularizedReward

-- The process: 1 state, reward 1 for `true` and 0 for `false`.
private def M0 : MDP Unit Bool ℝ := ⟨fun _ a => if a then 1 else 0, fun _ _ _ => 1⟩

-- Its transitions are stochastic.
private theorem hM0 : M0.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M0]⟩

-- The uniform law on the two actions.
private noncomputable def uniformBool : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    simpa using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)

-- The discount 1/2 lies in [0, 1).
private theorem hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num

-- The discount 1/2 lies in [0, 1).
private theorem hγ1 : (1 / 2 : ℝ) < 1 := by norm_num

-- Test section: shifted start, step 1/4, rate 3/4.
example (t : ℕ) : ∃ ξ₀ : Unit × Bool → ℝ,
    tiltPolicy (fun _ => uniformBool) 1 ξ₀ = tiltPolicy (fun _ => uniformBool) 1 0 ∧ ∃ C : ℝ,
      ∀ s, softOptimalValue M0 (1 / 2) 1 (fun _ => uniformBool) hM0 hγ0 hγ1 one_pos s -
        klRegularizedValue M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1
          (klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1 (1 / 4) ξ₀ t) s ≤
            (3 / 4) ^ t * C := by
  obtain ⟨-, hshift, c, hc⟩ := tiltPolicy_shift hM0 hγ0 hγ1 (fun _ => uniformBool) 1 0
  set ξ₀ : Unit × Bool → ℝ := fun p => (0 : Unit × Bool → ℝ) p + c p.1
  set Q := qValue M0 (1 / 2) (softOptimalValue M0 (1 / 2) 1 (fun _ => uniformBool) hM0 hγ0 hγ1
    one_pos)
  have hstart : ∀ s a, ξ₀ (s, a) ≤ qValue M0 (1 / 2) (klRegularizedValue M0 (1 / 2) hM0 hγ0 hγ1
      (fun _ => uniformBool) 1 (tiltPolicy (fun _ => uniformBool) 1 ξ₀)) s a := by
    rw [hshift c]; exact hc
  have hC : ∀ s a, Q s a - ξ₀ (s, a) ≤ ∑ p : Unit × Bool, |Q p.1 p.2 - ξ₀ p| := fun s a =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun p : Unit × Bool => |Q p.1 p.2 - ξ₀ p|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (s, a)))
  refine ⟨ξ₀, hshift c, ∑ p : Unit × Bool, |Q p.1 p.2 - ξ₀ p|, fun s => ?_⟩
  have h := ((klNpg_linear_rate hM0 hγ0 hγ1 (fun _ => uniformBool) one_pos (by norm_num : (0 : ℝ) <
    1 / 4) (by norm_num) ξ₀ hstart hC t).1 s).2
  norm_num at h ⊢
  exact h

-- Test section: the regularized values increase along the run with the step 1/4.
example (t : ℕ) :
    klRegularizedValue M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1
        (klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1 (1 / 4) 0 t) ≤
      klRegularizedValue M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1
        (klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1 (1 / 4) 0 (t + 1)) :=
  (klNpg_improvement hM0 hγ0 hγ1 _ one_pos (by norm_num) (by norm_num) 0 t).1

-- Test section: at the largest step 1/2 the exponent of `π_t` is 0, and a step gives
-- `π_ref(a) e^{Q(a)} / Z`.
example (ξ₀ : Unit × Bool → ℝ) (t : ℕ) : ∃ Z : Unit → ℝ, (∀ s, 0 < Z s) ∧ ∀ s a,
    (klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1 (1 / 2) ξ₀ (t + 1)).prob s a =
      (uniformBool a).toReal * Real.exp (qValue M0 (1 / 2) (klRegularizedValue M0 (1 / 2) hM0 hγ0
        hγ1 (fun _ => uniformBool) 1 (klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1
          (1 / 2) ξ₀ t)) s a) / Z s := by
  obtain ⟨Z, hZ, h⟩ := klNpgPolicy_succ hM0 hγ0 hγ1 (fun _ => uniformBool) one_pos (1 / 2) ξ₀ t
  refine ⟨Z, hZ, fun s a => ?_⟩
  rw [h]
  norm_num

-- Test section: at the largest step 1/2 the run is soft policy iteration.
example (t : ℕ) :
    klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1 (1 / 2) 0 (t + 1) =
      softImprove M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1
        (klNpgPolicy M0 (1 / 2) hM0 hγ0 hγ1 (fun _ => uniformBool) 1 (1 / 2) 0 t) :=
  (klNpg_soft_policy_iteration hM0 hγ0 hγ1 _ one_pos (by norm_num) 0).1 t

end CSLibExtTest.Algorithms.Lean.MDP.RegularizedNaturalPolicyGradient
