/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomWalshSupremum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- Both conclusions at `n = 3`, with the normalization, the inclusive event and the bounds
-- spelled out. Here the specialised threshold is `√(3/2) > 1`, so its event is empty.
example : ∀ t > 0, ((univ.filter (fun v : BoolCube 3 → Bool =>
      ∃ S, t ≤ |boolFourierCoeff 3 (fun x => cubeVal (v x)) S|)).card : ℝ) / 2 ^ (2 ^ 3 : ℕ) ≤
    2 * ((2 ^ 3 : ℕ) : ℝ) * Real.exp (-((2 ^ 3 : ℕ) : ℝ) * t ^ 2 / 2) :=
  (random_walsh_supremum 3).1

example : ((univ.filter (fun v : BoolCube 3 → Bool =>
      ∃ S, 2 * Real.sqrt ((3 : ℕ) : ℝ) / Real.sqrt ((2 ^ 3 : ℕ) : ℝ) ≤
        |boolFourierCoeff 3 (fun x => cubeVal (v x)) S|)).card : ℝ) / 2 ^ (2 ^ 3 : ℕ) ≤
    1 / (2 : ℝ) ^ 3 :=
  (random_walsh_supremum 3).2 (by decide)

-- At `n = 4` the specialised threshold is exactly `1`, and the constant table reaches it at the
-- empty character, so the inclusive event is nonempty and still has chance at most `1/16`.
example : let P := ((univ.filter (fun v : BoolCube 4 → Bool =>
      ∃ S, 2 * Real.sqrt ((4 : ℕ) : ℝ) / Real.sqrt ((2 ^ 4 : ℕ) : ℝ) ≤
        |boolFourierCoeff 4 (fun x => cubeVal (v x)) S|)).card : ℝ) / 2 ^ (2 ^ 4 : ℕ)
    0 < P ∧ P ≤ 1 / (2 : ℝ) ^ 4 := by
  intro P
  have s4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s16 : Real.sqrt ((2 ^ 4 : ℕ) : ℝ) = 4 := by
    rw [show ((2 ^ 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have tie : 2 * Real.sqrt ((4 : ℕ) : ℝ) / Real.sqrt ((2 ^ 4 : ℕ) : ℝ) =
      |boolFourierCoeff 4 (fun x => cubeVal ((fun _ => true : BoolCube 4 → Bool) x)) ∅| := by
    rw [s4, s16]; norm_num [boolFourierCoeff]
  refine ⟨div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => true,
    mem_filter.mpr ⟨mem_univ _, ∅, tie.le⟩⟩)) (by positivity), ?_⟩
  exact (random_walsh_supremum 4).2 (by decide)
