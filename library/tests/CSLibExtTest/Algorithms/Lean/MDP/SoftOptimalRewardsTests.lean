/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SoftOptimalRewards

/-!
# Tests for the rewards that make a policy soft-optimal

* One state: `r_v = λ log π + (1 - γ) v`, and two rewards with the same soft-optimal policy
  differ by a constant.
* Two states whose actions choose the next state, `γ = 1/2` and `λ = 1`: for the uniform policy,
  the potential `(1, 0)` gives a reward that depends on the action and still has the uniform
  soft-optimal policy, and shaping the zero reward by the same potential keeps its soft-optimal
  policy.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SoftOptimalRewards

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.SoftOptimalRewards

example (γ τ : ℝ) (p : Unit → Fin 2 → ℝ) (v : Unit → ℝ) (a : Fin 2) :
    rewardOf (fun _ _ _ => 1) γ τ p v () a = τ * Real.log (p () a) + (1 - γ) * v () := by
  simp [rewardOf]
  ring

example (r r' : Unit → Fin 2 → ℝ) (V V' : Unit → ℝ)
    (hV : IsSoftValue (fun _ _ _ => 1) (1 / 2) 1 r V)
    (hV' : IsSoftValue (fun _ _ _ => 1) (1 / 2) 1 r' V')
    (h : softPolicy (fun _ _ _ => 1) (1 / 2) 1 r V = softPolicy (fun _ _ _ => 1) (1 / 2) 1 r' V') :
    ∃ c, ∀ a, r' () a = r () a + c := by
  obtain ⟨Φ, hΦ⟩ := ((((softOptimal_rewards (fun _ _ _ => (1 : ℝ)) (1 / 2) 1 one_ne_zero).2.2
    (fun _ _ _ => zero_le_one) (fun _ _ => by simp) (by norm_num) (by norm_num)).2.2
    r r' V V' hV hV').1.1 h)
  exact ⟨Φ () / 2, fun a => by rw [hΦ]; simp; ring⟩

/-- Transitions to the state named by the action. -/
noncomputable def move : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ a s' => if s' = a then 1 else 0

/-- The uniform policy on two actions. -/
noncomputable def uniform : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

/-- The potential `(1, 0)`. -/
noncomputable def Φ₀ : Fin 2 → ℝ := ![1, 0]

theorem move_nonneg (s a s' : Fin 2) : 0 ≤ move s a s' := by
  unfold move
  split_ifs <;> norm_num

theorem move_sum (s a : Fin 2) : ∑ s', move s a s' = 1 := by
  simp [move]

example : softPolicy move (1 / 2) 1 (rewardOf move (1 / 2) 1 uniform Φ₀) Φ₀ = uniform ∧
    softPolicy move (1 / 2) 1 (rewardOf move (1 / 2) 1 uniform 0) 0 = uniform ∧
    rewardOf move (1 / 2) 1 uniform Φ₀ 0 0 ≠ rewardOf move (1 / 2) 1 uniform Φ₀ 0 1 := by
  have h := (softOptimal_rewards move (1 / 2) 1 one_ne_zero).1 uniform
    (fun _ _ => by norm_num [uniform]) (fun _ => by norm_num [uniform, Fin.sum_univ_two])
  refine ⟨(h Φ₀).2, (h 0).2, ?_⟩
  norm_num [rewardOf, move, uniform, Φ₀, Fin.sum_univ_two]

/-- The shaping of the zero reward by the potential `(1, 0)`. -/
noncomputable def shaped : Fin 2 → Fin 2 → ℝ :=
  fun s a => Φ₀ s - 1 / 2 * ∑ s', move s a s' * Φ₀ s'

example : shaped 0 0 ≠ shaped 0 1 := by
  norm_num [shaped, move, Φ₀, Fin.sum_univ_two]

example (V V' : Fin 2 → ℝ) (hV : IsSoftValue move (1 / 2) 1 0 V)
    (hV' : IsSoftValue move (1 / 2) 1 shaped V') :
    softPolicy move (1 / 2) 1 0 V = softPolicy move (1 / 2) 1 shaped V' :=
  (((softOptimal_rewards move (1 / 2) 1 one_ne_zero).2.2 move_nonneg move_sum (by norm_num)
    (by norm_num)).2.2 0 shaped V V' hV hV').1.2 ⟨Φ₀, fun s a => by simp [shaped]⟩

end CSLibExtTest.Algorithms.Lean.MDP.SoftOptimalRewards
