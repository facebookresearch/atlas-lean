/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PreferenceGames.TwoGroupsOfRaters

/-!
# Two groups of raters can prefer in a circle: examples

* Two groups of weight `1/2` with the rewards of the circle below: the majorities follow the
  summed reward, and there is no circle, also for rewards that depend on the prompt.
* Weight `2/3` for the first group: the margins `1/126`, `1/126` and `47/1110`, and the numbers of
  the examples.
* Weight `3/4`: the pooled preferences `61/120`, `61/120` and `55/104`, and the only von Neumann
  winner `(13, 45, 13)/71`.
* Three groups of weight `1/3`: the preferences `8/15`, and the uniform von Neumann winner.
-/

namespace CSLibExtTest.MachineLearning.PreferenceGames.TwoGroupsOfRaters

open Real (log exp)
open Cslib.MachineLearning Cslib.MachineLearning.PreferenceGame
open Cslib.MachineLearning.PreferenceGame.Unregularized

/-! ### Two groups of weight `1/2` -/

-- With the rewards `(0, log 2, 2 log 2)` and `(2 log 6, log 6, 0)` and equal weights, a majority
-- prefers the first answer to the second, since `2 log 6 > log 2 + log 6`.
example : 1 / 2 < pooledPreference ![1 / 2, 1 / 2]
    ![fun q : Unit × Fin 3 ↦ ![0, log 2, 2 * log 2] q.2, fun q ↦ ![2 * log 6, log 6, 0] q.2]
    () 0 1 := by
  rw [(pooledPreference_two_equal_groups _ _).1]
  have : log 2 < log 6 := Real.log_lt_log two_pos (by norm_num)
  simp
  linarith

-- Rewards that depend on the prompt.
private noncomputable def rB : Fin 2 → Bool × Fin 3 → ℝ :=
  ![fun q ↦ if q.1 then (q.2 : ℝ) else -(q.2 : ℝ), fun q ↦ (q.2 : ℝ) ^ 2]

-- With rewards that depend on the prompt there is still no circle at any prompt.
example (x : Bool) (a b c : Fin 3) : ¬ (1 / 2 < pooledPreference ![1 / 2, 1 / 2] rB x a b ∧
    1 / 2 < pooledPreference ![1 / 2, 1 / 2] rB x b c ∧
    1 / 2 < pooledPreference ![1 / 2, 1 / 2] rB x c a) := by
  have h := (pooledPreference_two_equal_groups (rB 0) (rB 1)).2 x a b c
  have hr : ![rB 0, rB 1] = rB := by
    funext k
    fin_cases k <;> rfl
  rwa [hr] at h

-- The rewards of the circle at `w = 2/3`.
private noncomputable def r23 : Fin 2 → Unit × Fin 3 → ℝ :=
  ![fun q ↦ ![0, log 2, 2 * log 2] q.2, fun q ↦ ![2 * log 6, log 6, 0] q.2]

-- With weights of sum `1`, the two orders of a pair sum to `1`.
example (y y' : Fin 3) :
    pooledPreference ![2 / 3, 1 / 3] r23 () y y' + pooledPreference ![2 / 3, 1 / 3] r23 () y' y =
      1 :=
  pooledPreference_add_swap (by simp [Fin.sum_univ_two]; norm_num) _ () y y'

/-! ### Weight `2/3` -/

-- The margins at `w = 2/3`.
example : let w : ℝ := 2 / 3
    let P := pooledPreference ![w, 1 - w] ![fun q : Unit × Fin 3 ↦ ![0, log (w / (2 * w - 1)),
      2 * log (w / (2 * w - 1))] q.2, fun q ↦ ![2 * log (2 * (3 * w - 1) / (2 * w - 1)),
      log (2 * (3 * w - 1) / (2 * w - 1)), 0] q.2] ()
    P 0 1 - 1 / 2 = 1 / 126 ∧ P 1 2 - 1 / 2 = 1 / 126 ∧ P 2 0 - 1 / 2 = 47 / 1110 := by
  intro w P
  obtain ⟨h1, h2, h3, -⟩ := pooledPreference_two_groups_cycle (X := Unit) (w := w)
    (by norm_num [w]) (by norm_num [w]) ()
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> norm_num [w]

-- The numbers of the examples at `w = 2/3`.
example : pooledPreference ![2 / 3, 1 / 3]
    ![fun q : Unit × Fin 3 ↦ ![0, log 2, 2 * log 2] q.2, fun q ↦ ![2 * log 6, log 6, 0] q.2]
    () 2 0 = 301 / 555 :=
  (pooledPreference_examples ()).1.2.2.1

-- The pooled preference at `w = 2/3` follows no Bradley–Terry model.
example : ¬ FollowsBradleyTerry (pooledPreference ![2 / 3, 1 / 3]
    ![fun q : Unit × Fin 3 ↦ ![0, log 2, 2 * log 2] q.2, fun q ↦ ![2 * log 6, log 6, 0] q.2]) :=
  (pooledPreference_examples ()).1.2.2.2.1

/-! ### Weight `3/4` -/

-- The pooled preference at `w = 3/4`, where `s = 3/2` and `t = 5`.
private noncomputable def P34 : Unit → Fin 3 → Fin 3 → ℝ :=
  pooledPreference ![3 / 4, 1 - 3 / 4]
    ![fun q : Unit × Fin 3 ↦ ![0, log (3 / 4 / (2 * (3 / 4) - 1)),
    2 * log (3 / 4 / (2 * (3 / 4) - 1))] q.2,
    fun q ↦ ![2 * log (2 * (3 * (3 / 4) - 1) / (2 * (3 / 4) - 1)),
      log (2 * (3 * (3 / 4) - 1) / (2 * (3 / 4) - 1)), 0] q.2]

-- The pooled preferences at `w = 3/4`.
private theorem P34_values : P34 () 0 1 = 61 / 120 ∧ P34 () 1 2 = 61 / 120 ∧
    P34 () 2 0 = 55 / 104 := by
  obtain ⟨h1, h2, h3, -⟩ := pooledPreference_two_groups_cycle (X := Unit) (w := 3 / 4)
    (by norm_num) (by norm_num) ()
  unfold P34
  refine ⟨?_, ?_, ?_⟩
  · linarith [h1.trans (by norm_num : _ = (1 : ℝ) / 120)]
  · linarith [h2.trans (by norm_num : _ = (1 : ℝ) / 120)]
  · linarith [h3.trans (by norm_num : _ = (3 : ℝ) / 104)]

-- The only von Neumann winner at `w = 3/4` gives the answers `13/71`, `45/71` and `13/71`.
example (π : PMF (Fin 3)) : IsVonNeumannWinner (P34 ()) π ↔
    (π 0).toReal = 13 / 71 ∧ (π 1).toReal = 45 / 71 ∧ (π 2).toReal = 13 / 71 := by
  obtain ⟨v01, v12, v20⟩ := P34_values
  have hc := three_answer_cycle P34 () (by rw [v01]; norm_num) (by rw [v12]; norm_num)
    (by rw [v20]; norm_num)
  rw [(hc.2 (pooledPreference_add_swap (by simp [Fin.sum_univ_two]) _ ())).1 π, v01, v12, v20]
  norm_num

/-! ### Three groups of weight `1/3` -/

-- The pooled preference of three groups of weight `1/3`.
private noncomputable def P3 : Unit → Fin 3 → Fin 3 → ℝ :=
  pooledPreference ![1 / 3, 1 / 3, 1 / 3] ![fun q : Unit × Fin 3 ↦ log 3 * ![2, 1, 0] q.2,
    fun q ↦ log 3 * ![0, 2, 1] q.2, fun q ↦ log 3 * ![1, 0, 2] q.2]

-- The only von Neumann winner of the three groups is uniform.
example (π : PMF (Fin 3)) : IsVonNeumannWinner (P3 ()) π ↔
    (π 0).toReal = 1 / 3 ∧ (π 1).toReal = 1 / 3 ∧ (π 2).toReal = 1 / 3 := by
  obtain ⟨v01, v12, v20⟩ := (pooledPreference_examples ()).2
  change P3 () 0 1 = 8 / 15 at v01
  change P3 () 1 2 = 8 / 15 at v12
  change P3 () 2 0 = 8 / 15 at v20
  have hc := three_answer_cycle P3 () (by rw [v01]; norm_num) (by rw [v12]; norm_num)
    (by rw [v20]; norm_num)
  rw [(hc.2 (pooledPreference_add_swap (by simp [Fin.sum_univ_three]; norm_num) _ ())).1 π, v01,
    v12, v20]
  norm_num

end CSLibExtTest.MachineLearning.PreferenceGames.TwoGroupsOfRaters
