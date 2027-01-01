/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ExplorationTimeStep

/-!
# Mean square distance from the mean path under fresh and held actions: tests

On the real line, two actions with the velocities `1` and `-1`, each of probability `1/2`, so that
the mean velocity is `0` and the variance is `1`:

* four steps of size `1/2` (time `2`): mean square distance `1`;
* time step `0`: no spread;
* holding each action for two steps of size `1/4`, over four decisions (time `2`): `1`;
* the bound of the first theorem with `L = 0` and `s = 1`, and the probability of a distance at
  least `2` after four steps of size `1/2`: at most `1/4`.

With one action, there is no spread.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.ExplorationTimeStepTests

open Finset Cslib.Algorithms.Lean.MarkovDecision.ExplorationTimeStep

-- The weights `1/2` of the two actions.
private noncomputable def p : Bool → ℝ := fun _ ↦ 1 / 2

-- The velocities `1` and `-1`.
private noncomputable def v : Bool → ℝ := fun b ↦ if b then 1 else -1

-- The weights add up to `1`.
private theorem sum_p : ∑ a, p a = 1 := by simp [p]

-- The variance of the velocity is `1`.
private theorem variance_v : ∑ a, p a * ‖v a - ∑ b, p b • v b‖ ^ 2 = 1 := by
  simp [p, v]

-- Four steps of size `1/2`: mean square distance `1`.
example : expectAfter (fun _ ↦ p) (fun _ ↦ v) (1 / 2) (fun x y ↦ ‖x - y‖ ^ 2) 4 0 0 = 1 := by
  rw [(expectAfter_sq_const p sum_p v (1 / 2)).1, variance_v]
  norm_num

-- Time step `0`: no spread.
example (k : ℕ) : expectAfter (fun _ ↦ p) (fun _ ↦ v) 0 (fun x y ↦ ‖x - y‖ ^ 2) k 0 0 = 0 := by
  rw [(expectAfter_sq_const p sum_p v 0).1]
  simp

-- Holding each action for two steps of size `1/4`, over four decisions: `1`.
example : expectHeld (fun _ ↦ p) (fun _ ↦ v) (1 / 4) 2 (fun x y ↦ ‖x - y‖ ^ 2) 4 0 0 = 1 := by
  rw [(expectAfter_sq_const p sum_p v (1 / 4)).2, variance_v]
  norm_num

-- One action: no spread.
example (w : ℝ) (δ : ℝ) (k : ℕ) :
    expectAfter (fun _ (_ : Unit) ↦ (1 : ℝ)) (fun _ _ ↦ w) δ (fun x y ↦ ‖x - y‖ ^ 2) k 0 0 = 0 := by
  rw [(expectAfter_sq_const (fun _ ↦ 1) (by simp) (fun _ ↦ w) δ).1]
  simp

-- The first theorem with `L = 0` and `s = 1`: the probability of a distance at least `2` after four
-- steps of size `1/2` is at most `1/4`.
example : expectAfter (fun _ ↦ p) (fun _ ↦ v) (1 / 2)
    (fun x y ↦ if (2 : ℝ) ≤ ‖x - y‖ then 1 else 0) 4 0 0 ≤ 1 / 4 := by
  have hlip : LipschitzWith 0 (meanVelocity (fun _ ↦ p) (fun _ ↦ v)) :=
    LipschitzWith.const' _
  have hs : ∀ z : ℝ, ∑ a, p a * ‖v a - meanVelocity (fun _ ↦ p) (fun _ ↦ v) z‖ ^ 2 ≤ 1 ^ 2 := by
    intro z
    rw [show meanVelocity (fun _ ↦ p) (fun _ ↦ v) z = ∑ b, p b • v b from rfl, variance_v]
    norm_num
  have h := (expectAfter_sq_le (π := fun _ ↦ p) (f := fun _ ↦ v) (fun _ _ ↦ by norm_num [p])
    (fun _ ↦ sum_p) hlip hs (δ := 1 / 2) (by norm_num)).2.2 4 0 2 (by norm_num)
  refine h.trans (le_of_eq ?_)
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.ExplorationTimeStepTests
