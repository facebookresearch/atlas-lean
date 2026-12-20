/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.TwoRungJobLadder
import Mathlib.Tactic.NormNum

/-!
# A stationary path with an individual deviation

The aggregate choice is active, but the individual searches passively. With tightness two,
the job-finding rate is three, the quit rate faced by a low-job firm is six, and the filling
rate is three halves. The same worker values cannot also solve the active worker's equation.
-/

namespace DomainsTest.Economics.Labor.TwoRungJobLadder

open Domains.Economics.Labor.TwoRungJobLadder Set

private noncomputable def economy : Parameters where
  r := 1
  p := 2
  yLow := 2
  yHigh := 4
  b := 1
  k := 2
  c := 93 / 52
  passive := 1
  extra := 1
  δ := 1
  matching v s := v + s

private noncomputable def stationary : Path where
  u _ := 1 / 4
  γ _ := 3 / 28
  ξ _ := 9 / 14
  v _ := 13 / 14
  θ _ := 2
  Ω _ := true
  U _ := 56 / 25
  eLow _ := 58 / 25
  eHigh _ := 78 / 25
  V _ := 0
  jLow _ := 1 / 2
  jHigh _ := 2
  wLow _ := 0
  wHigh _ := 4

private theorem admissible : economy.IsAdmissible := by
  refine ⟨by norm_num [economy], by norm_num [economy], by norm_num [economy],
    by norm_num [economy], by norm_num [economy], ?_, ?_, ?_⟩
  · intro v hv s hs
    exact ⟨(add_pos hv hs).le, fun z _ => (mul_add z v s).symm⟩
  · intro s _
    exact ⟨fun _ _ _ _ h => add_lt_add_left h s, (concaveOn_id (convex_Ioi 0)).add_const s⟩
  · intro v _
    exact ⟨fun _ _ _ _ h => add_lt_add_right h v,
      (concaveOn_const v (convex_Ioi 0)).add (concaveOn_id (convex_Ioi 0))⟩

example : IsJobLadder economy stationary (fun _ => false) := by
  refine ⟨admissible, fun t _ => ?_⟩
  norm_num [stationary, economy, Parameters.intensity, Parameters.BellmanAt, hasDerivWithinAt_const]

example : ¬ IsJobLadder economy stationary (fun _ => true) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, hLow, _⟩ := h.2 0 le_rfl
  unfold Parameters.BellmanAt at hLow
  have e := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ hLow
    (hasDerivWithinAt_const _ _ (58 / 25 : ℝ))
  norm_num [stationary, economy, Parameters.intensity] at e

-- A zero matching function has constant returns and is concave, but not strictly increasing.
example : ¬ ({ economy with matching := fun _ _ => 0 } : Parameters).IsAdmissible := by
  intro h
  obtain ⟨_, _, _, _, _, _, hv, _⟩ := h
  have hlt := (hv 1 one_pos).1 (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    (show (2 : ℝ) ∈ Ioi 0 from two_pos) one_lt_two
  exact lt_irrefl _ hlt

-- When everyone holds a high job the search pool is empty. In particular the convention
-- that division by zero gives zero cannot make zero tightness a solution.
example : ¬ IsJobLadder economy
    { stationary with u := fun _ => 0, γ := fun _ => 0, ξ := fun _ => 1, θ := fun _ => 0 }
    (fun _ => false) := by
  intro h
  obtain ⟨_, _, _, _, _, hs, _⟩ := h.2 0 le_rfl
  simp at hs

end DomainsTest.Economics.Labor.TwoRungJobLadder
