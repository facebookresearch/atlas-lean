/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta

open MetaMathlibExt Filter

-- The open unit ball is a non-degenerate instance: open, nonempty and bounded.
private theorem ball_open : IsOpen (Metric.ball ((0 : ℝ), (0 : ℝ)) (1 : ℝ)) :=
  Metric.isOpen_ball

private theorem ball_nonempty : (Metric.ball ((0 : ℝ), (0 : ℝ)) (1 : ℝ)).Nonempty :=
  ⟨((0 : ℝ), (0 : ℝ)), Metric.mem_ball_self (by norm_num)⟩

-- Both growth directions hold on the ball instance.
example : (fun n : ℝ => opx n {p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) (1 : ℝ) |
    ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))}) =Θ[Filter.atTop] (fun n : ℝ => n ^ 2) :=
  opx_rational_points_isTheta ball_open ball_nonempty

example : (fun n : ℝ => opx n {p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) (1 : ℝ) |
      ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))}) =O[Filter.atTop] (fun n : ℝ => n ^ 2) :=
  (opx_rational_points_isTheta ball_open ball_nonempty).1

example : ∃ C : ℝ, ∀ᶠ n : ℝ in Filter.atTop,
    n ^ 2 ≤ C * opx n {p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) (1 : ℝ) |
      ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
  have h2 := (opx_rational_points_isTheta ball_open ball_nonempty).2
  rw [Asymptotics.isBigO_iff] at h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg n), Real.norm_of_nonneg (opx_nonneg _ _)] at hn
  exact hn

-- The whole plane is a second non-degenerate instance: unbounded as well as open.
example : (fun n : ℝ => opx n {p ∈ (Set.univ : Set (ℝ × ℝ)) |
    ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))}) =Θ[Filter.atTop] (fun n : ℝ => n ^ 2) :=
  opx_rational_points_isTheta isOpen_univ Set.univ_nonempty

end MathlibExtTest.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
