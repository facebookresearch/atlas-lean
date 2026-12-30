/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AliasedStates

/-!
# Tests for two states that look the same

With `γ = 1/2` and `R = 1`: the two deterministic policies without memory have value `-1`, the
fair coin has value `0`, the clock has value `1`, no policy that does not see the state has a
value above `1`, and the optimal value when the state is seen is `2`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.AliasedStates

open Cslib.Algorithms.Lean.MarkovDecision

/-- The deterministic policy that always plays `a` has value `-1`. -/
example : (aliasedPOMDP 1).discountedValue (fun _ ↦ 1 / 2) ⟨fun _ _ ↦ PMF.pure true⟩ (1 / 2) =
    -1 := by
  have h := (aliased_memoryless_value (R := 1) (γ := 1 / 2) (by norm_num) (by norm_num)).1
    (PMF.pure true)
  beta_reduce at h
  rw [h]
  simp
  norm_num

/-- The deterministic policy that always plays `b` has value `-1`. -/
example : (aliasedPOMDP 1).discountedValue (fun _ ↦ 1 / 2) ⟨fun _ _ ↦ PMF.pure false⟩ (1 / 2) =
    -1 := by
  have h := (aliased_memoryless_value (R := 1) (γ := 1 / 2) (by norm_num) (by norm_num)).1
    (PMF.pure false)
  beta_reduce at h
  rw [h]
  simp
  norm_num

-- The fair coin on the two actions.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- The fair coin has value `0`. -/
example : (aliasedPOMDP 1).discountedValue (fun _ ↦ 1 / 2) ⟨fun _ _ ↦ coin⟩ (1 / 2) = 0 := by
  have h := (aliased_memoryless_value (R := 1) (γ := 1 / 2) (by norm_num) (by norm_num)).1 coin
  beta_reduce at h
  rw [h]
  simp [coin]

/-- The clock has value `1`, and no policy that does not see the state has a larger value. -/
example : (aliasedPOMDP 1).discountedValue (fun _ ↦ 1 / 2)
      ⟨fun t _ ↦ PMF.pure (decide (t % 2 = 0))⟩ (1 / 2) = 1 ∧
    ∀ π : ObsPolicy Bool Unit, (aliasedPOMDP 1).discountedValue (fun _ ↦ 1 / 2) π (1 / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := aliased_clock_value (R := 1) (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨h1.trans (by norm_num), fun π ↦ (h2 (by norm_num) π).trans (by norm_num)⟩

/-- When the state is seen, the optimal value is `2` in both states. -/
example (s : Fin 2) :
    optimalValue (aliasedPOMDP 1).toMDP (1 / 2) (aliasedPOMDP_stochastic 1).1 (by norm_num)
      (by norm_num) s = 2 := by
  rw [(aliased_state_seen_value (R := 1) (γ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).1 s]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.AliasedStates
