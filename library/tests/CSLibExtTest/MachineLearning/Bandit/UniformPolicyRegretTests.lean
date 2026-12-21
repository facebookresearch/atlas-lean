/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.UniformPolicyRegret

/-!
# Regret of the uniform policy with two arms: tests

The uniform policy `PMF.uniformFintype (Fin 2)` in every round satisfies the hypothesis of
`regret_uniform_two_arms`. Its regret is `0` with no round and on a table where the two arms
collect the same total, half the distance of the totals on a three-round table, and the formula
also holds on a table with negative and large rewards, outside `[0, 1]`. On the example table the
regret is `n/2`: `5/2` for `n = 5`, and `1` for `n = 2`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Adversarial.UniformPolicy

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- The policy that chooses each of the two arms with probability `1/2` in every round. -/
noncomputable def uniformPolicy : Policy 2 := fun _ _ ↦ PMF.uniformFintype (Fin 2)

theorem uniformPolicy_apply (t : ℕ) (h : Fin t → Fin 2 × ℝ) (i : Fin 2) :
    uniformPolicy t h i = 2⁻¹ := by
  simp [uniformPolicy, PMF.uniformFintype_apply]

/-- With no round, the regret is `0`. -/
example (x : Fin 0 → Fin 2 → ℝ) : regret uniformPolicy x = 0 := by
  rw [(regret_uniform_two_arms uniformPolicy uniformPolicy_apply).1]
  simp

/-- On a three-round table whose arms collect `2` and `1/2`, the regret is `3/4`. -/
example : regret uniformPolicy ![![1, 0], ![1, (1 : ℝ) / 2], ![0, 0]] = 3 / 4 := by
  rw [(regret_uniform_two_arms uniformPolicy uniformPolicy_apply).1]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [abs_of_pos]

/-- On a table where the two arms collect the same total, the regret is `0`. -/
example : regret uniformPolicy ![![1, 0], ![0, (1 : ℝ)]] = 0 := by
  rw [(regret_uniform_two_arms uniformPolicy uniformPolicy_apply).1]
  simp [Fin.sum_univ_two]

/-- The formula holds on real tables outside `[0, 1]`: arms that collect `-3` and `7` give the
regret `5`. -/
example : regret uniformPolicy ![![-3, 7]] = 5 := by
  rw [(regret_uniform_two_arms uniformPolicy uniformPolicy_apply).1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [abs_of_neg]

/-- On the example table, the regret over five rounds is `5/2`. -/
example : regret uniformPolicy (fun _ : Fin 5 ↦ ![(1 : ℝ), 0]) = 5 / 2 := by
  rw [(regret_uniform_two_arms uniformPolicy uniformPolicy_apply).2.1]
  norm_num

/-- On the example table, the regret over two rounds is `1`. -/
example : regret uniformPolicy (fun _ : Fin 2 ↦ ![(1 : ℝ), 0]) = 1 :=
  (regret_uniform_two_arms uniformPolicy uniformPolicy_apply).2.2

/-- The regret of the uniform policy with two arms is nonnegative. -/
example (n : ℕ) (x : Fin n → Fin 2 → ℝ) : 0 ≤ regret uniformPolicy x := by
  rw [(regret_uniform_two_arms uniformPolicy uniformPolicy_apply).1]
  positivity

end CSLibExtTest.MachineLearning.Bandit.Adversarial.UniformPolicy
