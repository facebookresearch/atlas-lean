/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.InfiniteVarianceBranchingTails

@[expose] public section

open PopulationDynamics.InfiniteVarianceBranching Real

-- Deterministic diagnostic: for pi2 = 3/16 the correct length is 4, not 1.
example : deriv (deriv (fun x : ℝ => (1 + (1 / 4) * x) ^ (-2 : ℝ))) 0 / 2 = 3 / 16 :=
  (binary_profile_scale_iff _ _).2 (by norm_num)

example : deriv (deriv (fun x : ℝ => (1 + 1 * x) ^ (-2 : ℝ))) 0 / 2 ≠ 3 / 16 := by
  rw [ne_eq, binary_profile_scale_iff]
  norm_num

-- A grandchild is born only if both child indices exist at their respective parents.
example (m : Marks) (i j : ℕ) : born m [j, i] ↔ i < (m []).2.1 ∧ j < (m [i]).2.1 := by
  simp [born]

example (m : Marks) (i : ℕ) : displacement m [i] = (m []).2.2 (m []).1.toNNReal := by
  simp [displacement]

-- Only born words count: if the root is childless, even arbitrarily long unvisited marks are inert.
example (m : Marks) (h : (m []).2.1 = 0) : extinctionTime m = ENNReal.ofReal (m []).1 := by
  classical
  have hroot (v : List ℕ) (hv : born m v) : v = [] := by
    induction v with
    | nil => rfl
    | cons j v ih =>
      have hv0 := ih hv.1
      subst v
      exact False.elim (Nat.not_lt_zero _ (h ▸ hv.2))
  unfold extinctionTime
  refine le_antisymm (iSup_le (fun v => ?_)) (le_iSup_of_le [] (by simp [born, deathTime]))
  by_cases hv : born m v
  · rw [hroot v hv]
    simp [born, deathTime]
  · simp [hv]

-- A child's clock starts only when its parent dies.
example (m : Marks) (j : ℕ) : deathTime m [j] =
    ENNReal.ofReal (m []).1 + ENNReal.ofReal (m [j]).1 := rfl
