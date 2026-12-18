/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MonotonePolygonDefinitions
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the monotone polygon predicates on vertex sequences -/

open MathlibExt.Geometry.MonotonePolygons

/-- Projection onto the `y`-axis is the height. -/
private theorem projectionCoordinate_vertical (p : ℝ × ℝ) :
    projectionCoordinate (0, 0) (0, 1) p = p.2 := by
  simp [projectionCoordinate]

/-- The zero direction gives no line: no chain is monotone along it. -/
example (p : Fin 3 → ℝ × ℝ) (o : ℝ × ℝ) :
    ¬ monotonePolygonDefinitions.chainMonotone p o 0 :=
  fun h => h.1 rfl

/-- Heights `0, 1, 1, 3`: monotone along the `y`-axis, with two consecutive vertices at the same
height. -/
example : monotonePolygonDefinitions.chainMonotone
    ![((0 : ℝ), (0 : ℝ)), (1, 1), (5, 1), (2, 3)] (0, 0) (0, 1) := by
  refine (monotonePolygonDefinitions.chainMonotone_iff _ _ _ (by simp)).2 (Or.inl ?_)
  simp only [projectionCoordinate_vertical]
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  fin_cases i <;> norm_num

/-- Heights `3, 1, 1, 0`: the reversed chain is monotone too, by the weakly decreasing case. -/
example : monotonePolygonDefinitions.chainMonotone
    ![((2 : ℝ), (3 : ℝ)), (5, 1), (1, 1), (0, 0)] (0, 0) (0, 1) := by
  refine (monotonePolygonDefinitions.chainMonotone_iff _ _ _ (by simp)).2 (Or.inr ?_)
  simp only [projectionCoordinate_vertical]
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i <;> norm_num

/-- Heights `0, 2, 1` double back: not monotone along the `y`-axis. -/
example : ¬ monotonePolygonDefinitions.chainMonotone
    ![((0 : ℝ), (0 : ℝ)), (0, 2), (0, 1)] (0, 0) (0, 1) := by
  rw [monotonePolygonDefinitions.chainMonotone_iff _ _ _ (by simp)]
  simp only [projectionCoordinate_vertical]
  rintro (h | h)
  · have := h (show (1 : Fin 3) ≤ 2 by decide)
    norm_num at this
  · have := h (show (0 : Fin 3) ≤ 1 by decide)
    norm_num at this

/-- Fewer than three vertices: not simple, so not monotone along any line. -/
example (v : Fin 2 → ℝ × ℝ) (o d : ℝ × ℝ) :
    ¬ monotonePolygonDefinitions.polygonMonotone v o d :=
  fun h => absurd h.1.1 (by norm_num)

/-- Fewer than three vertices: not simple, so no interior cusp. -/
example (v : Fin 2 → ℝ × ℝ) (i : Fin 2) : ¬ monotonePolygonDefinitions.interiorCusp v i :=
  fun h => absurd h.1.1 (by norm_num)

/-- `y`-monotone means monotone along the line through the origin with direction `(0, 1)`. -/
example {n : ℕ} (v : Fin n → ℝ × ℝ) :
    monotonePolygonDefinitions.yMonotone v ↔
      monotonePolygonDefinitions.polygonMonotone v (0, 0) (0, 1) :=
  monotonePolygonDefinitions.yMonotone_iff v

/-- With four vertices, the forward chain of one edge and the backward chain of three edges from
vertex `0` both end at vertex `1`. -/
example (v : Fin 4 → ℝ × ℝ) :
    forwardChain v 0 1 (Fin.last 1) = v 1 ∧ backwardChain v 0 3 (Fin.last 3) = v 1 := by
  constructor <;> rfl
