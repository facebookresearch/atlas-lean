/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomPointsAgainstGrids

/-!
# Tests for random points against grids

* `one_point`: one uniform point is at mean distance `1/2` from `0` and `1`, and `1/4` from `1/2`.
* `ends_and_middle`: the bound `1/(n + 1)` is attained at `0` and `1/(2(n + 1))` at the middle.
* `one_number`: with `d = 1` and `n = 3` trials, random points lose at most `1/4` on average for the
  score `-|y - 1/3|`, and every three numbers lose at least `1/6` for some score.
* `nine_trials`: with `d = 2` and `m = 3`, so nine trials, a grid loses at least `1/6` for some
  score of one coordinate, random points lose at most `1/10` on average and the diagonal of
  midpoints at most `1/18`; for scores that are `1`-Lipschitz for the maximum distance, every set of
  `15 < 16` points loses at least `1/6` for some score, and the midpoint grid loses at most `1/6`.
* `diagonal_compare`: `1/(2n)` is at most `1/(n + 1)` and `1/(2m)` when `n = m ^ d` and `m, d ≥ 1`.
* `extend_score`: a score that is `1`-Lipschitz on `[0, 1]` extends to the whole line.
* `ratio`: the factor `(m^d + 1)/(2m)` is `1` for `d = 1` and `m = 1`, below `1` for `d = 1` and
  `m ≥ 2`, and `5/3` for `d = 2` and `m = 3`.
-/

open MeasureTheory Set MathlibExt.GameTheory.GraphInfluenceModels
  MathlibExt.Probability.RandomPointsAgainstGrids

namespace MathlibExtTest.Probability.RandomPointsAgainstGrids

theorem one_point :
    ∫ u, ⨅ j, |0 - u j| ∂(uniformCoordinates (Fin 1)) = 1 / 2 ∧
    ∫ u, ⨅ j, |1 - u j| ∂(uniformCoordinates (Fin 1)) = 1 / 2 ∧
    ∫ u, ⨅ j, |1 / 2 - u j| ∂(uniformCoordinates (Fin 1)) = 1 / 4 := by
  have h := nearest_point_on_interval.1 (n := 1) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h 0 ⟨le_rfl, zero_le_one⟩]
    norm_num
  · rw [h 1 ⟨zero_le_one, le_rfl⟩]
    norm_num
  · rw [h (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num

theorem ends_and_middle (n : ℕ) :
    (1 + |1 - 2 * (0 : ℝ)| ^ (n + 1)) / (2 * (n + 1)) = 1 / (n + 1) ∧
    (1 + |1 - 2 * (1 / 2 : ℝ)| ^ (n + 1)) / (2 * (n + 1)) = 1 / (2 * (n + 1)) ∧
    (1 + |1 - 2 * (1 / 4 : ℝ)| ^ (n + 1)) / (2 * (n + 1)) ≠ 1 / (n + 1) := by
  have h := nearest_point_on_interval.2.1 n
  refine ⟨((h 0 ⟨le_rfl, zero_le_one⟩).2.2.1).2 (Or.inl rfl),
    ((h (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2).2 rfl, fun h' => ?_⟩
  rcases ((h (1 / 4) ⟨by norm_num, by norm_num⟩).2.2.1).1 h' with h'' | h'' <;> norm_num at h''

-- The score `y ↦ -|y - 1/3|`, largest at `1/3`.
theorem lipschitz_score : LipschitzWith 1 fun y : ℝ => -|y - 1 / 3| :=
  LipschitzWith.of_dist_le_mul fun y z => by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show -|y - 1 / 3| - -|z - 1 / 3| = |z - 1 / 3| - |y - 1 / 3| by ring]
    have h := abs_abs_sub_abs_le_abs_sub (z - 1 / 3) (y - 1 / 3)
    rw [show z - 1 / 3 - (y - 1 / 3) = z - y by ring, abs_sub_comm z y] at h
    exact h

theorem one_number :
    ∫ u, (-|1 / 3 - 1 / 3| - ⨆ j, -|u j 0 - 1 / 3|)
        ∂(Measure.pi fun _ : Fin 3 => uniformCoordinates (Fin 1)) ≤ 1 / 4 ∧
    ∀ A : Fin 1 → Fin 3 → ℝ, ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      ∃ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ univ.pi fun j => range (A j), 1 / 6 ≤ g x - g (y 0) := by
  refine ⟨?_, fun A => ?_⟩
  · have h := random_points_against_grids.1 (n := 3) (d := 1) (by norm_num) 0 _ lipschitz_score
      (1 / 3) ⟨by norm_num, by norm_num⟩
    norm_num at h ⊢
    linarith
  · obtain ⟨g, hg, x, hx, h⟩ := random_points_against_grids.2.1 A 0
    exact ⟨g, hg, x, hx, fun y hy => by have := h y hy; norm_num at this ⊢; linarith⟩

theorem nine_trials :
    ∫ u, (-|1 / 3 - 1 / 3| - ⨆ j, -|u j 1 - 1 / 3|)
        ∂(Measure.pi fun _ : Fin 9 => uniformCoordinates (Fin 2)) ≤ 1 / 10 ∧
    (∀ A : Fin 2 → Fin 3 → ℝ, ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      ∃ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ univ.pi fun j => range (A j), 1 / 6 ≤ g x - g (y 1)) ∧
    (∀ g : ℝ → ℝ, LipschitzWith 1 g → ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ k : Fin 9, g x - g ((2 * (k : ℝ) + 1) / 18) ≤ 1 / 18) ∧
    (∀ P : Fin 15 → Fin 2 → ℝ, ∃ f : (Fin 2 → ℝ) → ℝ, LipschitzWith 1 f ∧
      ∃ x ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ k, 1 / 6 ≤ f x - f (P k)) ∧
    (∀ f : (Fin 2 → ℝ) → ℝ, LipschitzWith 1 f → ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1,
      ∃ k : Fin 2 → Fin 3, f x - f (fun j => (2 * k j + 1) / 6) ≤ 1 / 6) := by
  refine ⟨?_, fun A => ?_, fun g hg x hx => ?_, fun P => ?_, fun f hf x hx => ?_⟩
  · have h := random_points_against_grids.1 (n := 9) (d := 2) (by norm_num) 1 _ lipschitz_score
      (1 / 3) ⟨by norm_num, by norm_num⟩
    norm_num at h ⊢
    linarith
  · obtain ⟨g, hg, x, hx, h⟩ := random_points_against_grids.2.1 A 1
    exact ⟨g, hg, x, hx, fun y hy => by have := h y hy; norm_num at this ⊢; linarith⟩
  · obtain ⟨k, hk⟩ := random_points_against_grids.2.2.1 (n := 9) (d := 2) (by norm_num) 0 g hg x hx
    refine ⟨k, ?_⟩
    norm_num at hk ⊢
    exact hk
  · obtain ⟨f, hf, x, hx, h⟩ := random_points_against_grids.2.2.2.2 (d := 2) (m := 3)
      (by norm_num) P
    refine ⟨f, hf, x, hx, fun k => ?_⟩
    have := h k
    norm_num at this ⊢
    exact this
  · obtain ⟨k, hk⟩ := random_points_against_grids.2.2.2.1 (m := 3) (by norm_num) f hf x hx
    refine ⟨k, ?_⟩
    norm_num at hk ⊢
    exact hk

-- For `n = m ^ d` and `m, d ≥ 1`, the diagonal bound `1/(2n)` is at most both the random
-- mean-loss bound `1/(n + 1)` and the midpoint grid bound `1/(2m)` for scores of one coordinate.
theorem diagonal_compare (n m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hn : n = m ^ d) :
    1 / (2 * (n : ℝ)) ≤ 1 / (n + 1) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / (2 * m) := by
  have hmn : m ≤ n := by
    rw [hn]
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ d := Nat.pow_le_pow_right hm hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem extend_score {g : ℝ → ℝ} (hg : LipschitzOnWith 1 g (Icc 0 1)) :
    ∃ h : ℝ → ℝ, LipschitzWith 1 h ∧ EqOn g h (Icc 0 1) :=
  hg.extend_real

theorem ratio (m : ℕ) (hm : 2 ≤ m) :
    ((1 : ℝ) ^ 1 + 1) / (2 * 1) = 1 ∧ ((m : ℝ) ^ 1 + 1) / (2 * m) < 1 ∧
      ((3 : ℝ) ^ 2 + 1) / (2 * 3) = 5 / 3 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [div_lt_one (by positivity)]
  linarith

end MathlibExtTest.Probability.RandomPointsAgainstGrids
