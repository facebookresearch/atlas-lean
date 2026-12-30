/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MunchausenValueIteration

/-!
# Munchausen value iteration: tests

* One state, two actions with rewards `1` and `0`, `γ = 0`, `α = 1/2` and `τ = 1`: the fixed
  point of the soft Bellman operator is the reward, and the action gap of the second action in
  the iterates tends to `2 = 1/(1 - α)` times its gap `1`, whatever the start (not
  `3 = (1 + α)/(1 - α)`).
* For `α = 0` the limit is the fixed point of the soft Bellman operator itself, which the
  Munchausen operator, then soft value iteration at temperature `τ`, fixes.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.MunchausenValueIterationTests

open Finset Filter Cslib.Algorithms.Lean.MarkovDecision
open scoped Topology

/-- The rewards of the example: `1` for the first action, `0` for the second. -/
def rEx : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else 0

/-- The transitions of the example, to the single state. -/
def PEx : Unit → Bool → Unit → ℝ := fun _ _ _ ↦ 1

-- The largest reward of the example is `1`.
theorem sup'_rEx : univ.sup' univ_nonempty (rEx ()) = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
  · cases b <;> simp [rEx]
  · simp [rEx]

-- With `α = 1/2` the action gap `1` of the second action becomes `2` in the limit.
example (q₀ : Unit → Bool → ℝ) :
    let M : (Unit → Bool → ℝ) → Unit → Bool → ℝ := fun q s a ↦
      rEx s a + 1 / 2 * (q s a - 1 * Real.logSumExp (fun b ↦ q s b / 1)) +
        0 * ∑ y, PEx s a y * (1 * Real.logSumExp fun b ↦ q y b / 1)
    Tendsto (fun k ↦ univ.sup' univ_nonempty ((M^[k] q₀) ()) - (M^[k] q₀) () false) atTop
      (𝓝 2) := by
  intro M
  obtain ⟨-, hall⟩ := munchausen_value_iteration rEx PEx (fun _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ by simp [PEx]) (γ := 0) (α := 1 / 2) (τ := 1) le_rfl zero_lt_one
    (by norm_num) (by norm_num) zero_lt_one
  have hfix : (fun s a ↦ rEx s a + 0 * ∑ y, PEx s a y *
      ((1 - 1 / 2) * 1 * Real.logSumExp fun b ↦ rEx y b / ((1 - 1 / 2) * 1))) = rEx := by
    funext s a
    simp
  have h := (hall rEx hfix).2.2.2.1 q₀ () false
  rw [sup'_rEx] at h
  convert h using 2
  simp [rEx]
  norm_num

-- With `α = 0` the limit is the fixed point of the soft Bellman operator, and the Munchausen
-- operator fixes it.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (r : S → A → ℝ)
    (P : S → A → S → ℝ) (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1) {γ τ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) (Q : S → A → ℝ)
    (hQ : (fun s a ↦ r s a + γ * ∑ y, P s a y * (τ * Real.logSumExp fun b ↦ Q y b / τ)) = Q) :
    (fun s a ↦ r s a + 0 * (Q s a - τ * Real.logSumExp (fun b ↦ Q s b / τ)) +
      γ * ∑ y, P s a y * (τ * Real.logSumExp fun b ↦ Q y b / τ)) = Q := by
  obtain ⟨-, hall⟩ := munchausen_value_iteration r P hP0 hP1 (α := 0) hγ0 hγ1 le_rfl
    zero_lt_one hτ
  have hQ' : (fun s a ↦ r s a + γ * ∑ y, P s a y *
      ((1 - 0) * τ * Real.logSumExp fun b ↦ Q y b / ((1 - 0) * τ))) = Q := by
    simpa using hQ
  have h := (hall Q hQ').1.1
  have hinf : (fun s a ↦ (Q s a - 0 * ((1 - 0) * τ *
      Real.logSumExp fun b ↦ Q s b / ((1 - 0) * τ))) / (1 - 0)) = Q := by
    funext s a
    simp
  rw [hinf] at h
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.MunchausenValueIterationTests
