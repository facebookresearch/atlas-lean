/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.VerticalRayParity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace EuclideanGeometry

-- The horizontal and vertical closed sides of the unit square, one index per edge.
private def squareSide : Fin 4 → Set (ℝ × ℝ) :=
  ![{p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0}, {p | p.1 = 1 ∧ p.2 ∈ Set.Icc 0 1},
    {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 1}, {p | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1}]

-- A ray at an interior abscissa sees precisely the horizontal sides strictly above it.
private theorem crossings {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (i : Fin 4) :
    (∃ p ∈ squareSide i, p.1 = x ∧ y < p.2) ↔
      (i = 0 ∧ y < 0) ∨ (i = 2 ∧ y < 1) := by
  have hx0 := hx.1
  have hx1 := hx.2
  fin_cases i <;> simp [squareSide, Set.mem_Icc, hx0.le, hx1.le, hx0.ne, hx1.ne', Prod.exists]

private theorem parity_eq {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    verticalRayParity squareSide (x, y) =
      ((Finset.univ.filter fun i : Fin 4 ↦ (i = 0 ∧ y < 0) ∨ (i = 2 ∧ y < 1)).card % 2 == 1) := by
  classical
  unfold verticalRayParity
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact crossings hx i

-- Just above and just below the bottom edge the counts are one and two. The ray from the
-- boundary itself excludes its base point. Above the top edge, no edge is hit.
example : verticalRayParity squareSide (1/2, 1/10) = true ∧
    verticalRayParity squareSide (1/2, -1/10) = false ∧
    verticalRayParity squareSide (1/2, 0) = true ∧
    verticalRayParity squareSide (1/2, 2) = false := by
  simp only [parity_eq (show (1/2 : ℝ) ∈ Set.Ioo 0 1 by constructor <;> norm_num)]
  norm_num
  decide

end EuclideanGeometry
