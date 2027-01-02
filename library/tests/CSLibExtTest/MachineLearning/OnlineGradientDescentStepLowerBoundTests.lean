/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OnlineGradientDescentStepLowerBound

/-!
# Tests for the regret of constant-step online gradient descent

* For every constant step, some sign sequence forces regret at least `D G √T / 12`, the form of
  the lower bound of `CSLibExt.MachineLearning.OnlineConvexLowerBound`.
* With `D = 2`, `G = 1` and `η = 1`, the all-plus sequence of four rounds costs exactly `1`.
* A step with `η G ≥ D / 2` makes the alternating sequence cost `D G / 2` every two rounds.
-/

namespace CSLibExtTest.MachineLearning.OnlineGradientDescentStepLowerBound

open Finset Cslib.MachineLearning.OnlineConvexLowerBound

-- Test section: some sign sequence forces regret at least `D G √T / 12`.
example {D G η : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hη : 0 ≤ η) (T : ℕ) :
    ∃ σ : Fin T → Bool, D * G * √T / 12 ≤
      regret T (fun t s => ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
        (fun i _ => if h : i < t then BooleanCube.cubeVal (s ⟨i, h⟩) * G else 0) η 0 t) D G σ := by
  obtain ⟨-, -, h⟩ := ogd_constant_step_regret hD hG hη T
  rcases le_max_iff.1 h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

-- Test section: the all-plus sequence of four rounds, with `D = 2`, `G = 1` and `η = 1`.
example : regret 4 (fun t s => ogdIter (fun y => max (-(2 / 2)) (min (2 / 2) y))
      (fun i _ => if h : i < t then BooleanCube.cubeVal (s ⟨i, h⟩) * 1 else 0) 1 0 t) 2 1
      (fun _ => true) = 1 := by
  rw [(ogd_constant_step_regret (D := 2) (G := 1) (η := 1) (by norm_num) (by norm_num)
    (by norm_num) 4).1]
  norm_num [sum_range_succ, max_def]

-- Test section: a large step and the alternating sequence.
example {D G η : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hη : 0 ≤ η) (hηG : D / 2 ≤ η * G) (T : ℕ) :
    ((T / 2 : ℕ) : ℝ) * G * (D / 2) ≤
      regret T (fun t s => ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
        (fun i _ => if h : i < t then BooleanCube.cubeVal (s ⟨i, h⟩) * G else 0) η 0 t) D G
        (fun t => decide (Even t.val)) := by
  obtain ⟨-, h, -⟩ := ogd_constant_step_regret hD hG hη T
  rwa [min_eq_right hηG] at h

end CSLibExtTest.MachineLearning.OnlineGradientDescentStepLowerBound
