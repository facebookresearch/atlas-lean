/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DirectionalClusterGraph

open DirectionalClusterGraph Set
open scoped ContDiff

-- The assigned value on the vertical axis is zero even at nonzero ordinate.
example : quotient (0, 3) = 0 ∧ quotient (1, 2) = 10 := by norm_num [quotient]

-- Lebl II, Exercise 8.3.16: every Euclidean unit direction, but no continuity at any axis point.
example : (∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 = 1 → HasLineDerivAt ℝ quotient 0 0 v) ∧
    (∀ y : ℝ, ¬ ContinuousAt quotient (0, y)) := by
  exact ⟨fun v _ => (line_restriction v).2, fun y h => ((regularity (0, y)).1.mp h) rfl⟩

-- The full quadratic restriction is stronger than just its derivative at zero.
example (t : ℝ) : quotient (t • ((1, 2) : ℝ × ℝ)) = 10 * t ^ 2 := by
  rw [(line_restriction ((1, 2) : ℝ × ℝ)).1]; norm_num [quotient]; ring

-- Height −7 is approached at the origin; over (0,1) zero is the only possible finite height.
example : (((0, 0), -7) : (ℝ × ℝ) × ℝ) ∈ closure (univ.graphOn quotient) ∧
    ∀ z : ℝ, (((0, 1), z) : (ℝ × ℝ) × ℝ) ∈ closure (univ.graphOn quotient) ↔ z = 0 := by
  rw [closure_graph]; refine ⟨Or.inr rfl, fun z => ?_⟩
  simp [mem_graphOn, quotient, Prod.zero_eq_mk, eq_comm]

-- Smoothness away from the axis and its failure at the origin use opposite implications.
example : ContinuousAt quotient (-1, 0) ∧ ContDiffAt ℝ ∞ quotient (-1, 0) ∧
    ¬ ContDiffAt ℝ ∞ quotient (0, 0) := by
  have hx : ((-1, 0) : ℝ × ℝ).1 ≠ 0 := by norm_num
  exact ⟨(regularity _).1.mpr hx, (regularity _).2.mpr hx, fun h => ((regularity _).2.mp h) rfl⟩
