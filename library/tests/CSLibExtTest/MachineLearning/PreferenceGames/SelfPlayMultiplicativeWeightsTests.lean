/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PreferenceGames.SelfPlayMultiplicativeWeights

/-! Tests for `CSLibExt.MachineLearning.PreferenceGames.SelfPlayMultiplicativeWeights`. -/

namespace CSLibExtTest.MachineLearning.PreferenceGames.SelfPlayMultiplicativeWeights

open Cslib.MachineLearning.PreferenceGame.Unregularized
open Cslib.MachineLearning.PreferenceGame.SelfPlay

-- The strict preference on `Bool`: `true` always beats `false`, and a tie is `1/2`.
noncomputable def strict (y y' : Bool) : ℝ := if y = y' then 1 / 2 else if y then 1 else 0

theorem strict_nonneg (y y' : Bool) : 0 ≤ strict y y' := by
  unfold strict; split_ifs <;> norm_num

theorem strict_add_swap (y y' : Bool) : strict y y' + strict y' y = 1 := by
  cases y <;> cases y' <;> norm_num [strict]

-- The preference of a response over a policy lies in `[0, 1]`.
example (π : PMF Bool) (y : Bool) : 0 ≤ gain strict π y ∧ gain strict π y ≤ 1 :=
  gain_mem_Icc strict_nonneg strict_add_swap π y

-- The average of the first iterate is the uniform start.
example (η : ℝ) (y : Bool) : (average strict η 1 y).toReal = 1 / 2 := by
  rw [average_toReal]
  simp [iterate, uniform_toReal]

-- With no rounds the regret bound reads `0 ≤ log 2 / η`.
example {η : ℝ} (hη : 0 < η) (π : PMF Bool) :
    ∑ t : Fin 0, preference strict π (iterate strict η t) -
        ∑ t : Fin 0, preference strict (iterate strict η t) (iterate strict η t) ≤
      Real.log (Fintype.card Bool) / η + η * (0 : ℕ) / 8 :=
  sum_preference_sub_le strict_nonneg strict_add_swap hη 0 π

-- After ten rounds with step size `1`, the average is preferred to every policy with
-- probability at least `1/2 - (log 2 / 10 + 1/8)`.
example (π : PMF Bool) :
    1 / 2 - (Real.log 2 / (1 * (10 : ℕ)) + 1 / 8) ≤ preference strict (average strict 1 10) π := by
  have h := (preference_average_le strict_nonneg strict_add_swap one_pos 10 π).2.2
  simpa using h

-- The tuned step size on two responses gives the tolerance `√(log 2 / (2T))`.
example (T : ℕ) [NeZero T] (π : PMF Bool) :
    1 / 2 - Real.sqrt (Real.log 2 / (2 * T)) ≤
      preference strict (average strict (Real.sqrt (8 * Real.log 2 / T)) T) π := by
  have h := (preference_average_le_sqrt strict_nonneg strict_add_swap (by simp) T π).2
  simpa using h

end CSLibExtTest.MachineLearning.PreferenceGames.SelfPlayMultiplicativeWeights
