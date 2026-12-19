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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests of the monotone polygon predicates on vertex sequences -/

open MathlibExt.Geometry.MonotonePolygons
open MathlibExt.Geometry.SegmentVisibilityShared (IsSimplePolygon edge)
open Cslib.Algorithms.Lean.Geometry (cross)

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

/-! ### A simple polygon with an interior cusp -/

/-- A horizontal segment, traversed left to right. -/
private theorem segment_horizontal {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    segment ℝ (a, c) (b, c) = {p | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = c} := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc h]
  ext ⟨x, y⟩
  simp [and_assoc, eq_comm]

/-- A horizontal segment, traversed right to left. -/
private theorem segment_horizontal' {a b : ℝ} (h : b ≤ a) (c : ℝ) :
    segment ℝ (a, c) (b, c) = {p | b ≤ p.1 ∧ p.1 ≤ a ∧ p.2 = c} := by
  rw [segment_symm, segment_horizontal h]

/-- A vertical segment, traversed upwards. -/
private theorem segment_vertical {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    segment ℝ (c, a) (c, b) = {p | a ≤ p.2 ∧ p.2 ≤ b ∧ p.1 = c} := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc h]
  ext ⟨x, y⟩
  simp [and_assoc, eq_comm, and_comm, and_left_comm]

/-- A vertical segment, traversed downwards. -/
private theorem segment_vertical' {a b : ℝ} (h : b ≤ a) (c : ℝ) :
    segment ℝ (c, a) (c, b) = {p | b ≤ p.2 ∧ p.2 ≤ a ∧ p.1 = c} := by
  rw [segment_symm, segment_vertical h]

/-- An L-shaped hexagon, listed counterclockwise. Its vertex `3`, at `(2, 1)`, is reflex, with
neighbours `(3, 1)` at the same height and `(2, 2)` above. -/
private def hexagon : Fin 6 → ℝ × ℝ := ![(0, 0), (3, 0), (3, 1), (2, 1), (2, 2), (0, 2)]

/-- The same hexagon, listed clockwise. Its vertex `3` is again `(2, 1)`. -/
private def hexagonCW : Fin 6 → ℝ × ℝ := ![(0, 0), (0, 2), (2, 2), (2, 1), (3, 1), (3, 0)]

/-- The hexagon is simple: consecutive edges meet only at their shared vertex, and the other
pairs of edges are disjoint. -/
private theorem hexagon_simple : IsSimplePolygon hexagon := by
  refine ⟨by norm_num, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> norm_num [hexagon, finRotate_apply]
  · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      norm_num [edge, hexagon, finRotate_apply, segment_horizontal, segment_horizontal',
        segment_vertical, segment_vertical']
    all_goals first
      | ext ⟨x, y⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
          constructor <;> linarith
        · rintro ⟨rfl, rfl⟩
          norm_num
      | rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        simp only at h1 h2 h3 h4 h5 h6
        linarith

/-- The clockwise listing is simple too. -/
private theorem hexagonCW_simple : IsSimplePolygon hexagonCW := by
  refine ⟨by norm_num, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> norm_num [hexagonCW, finRotate_apply]
  · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      norm_num [edge, hexagonCW, finRotate_apply, segment_horizontal, segment_horizontal',
        segment_vertical, segment_vertical']
    all_goals first
      | ext ⟨x, y⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
          constructor <;> linarith
        · rintro ⟨rfl, rfl⟩
          norm_num
      | rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        simp only at h1 h2 h3 h4 h5 h6
        linarith

/-- Counterclockwise, twice the signed area is `10` and the turn at `(2, 1)` is `-1`. -/
example : signedArea2 hexagon = 10 ∧
    cross (hexagon 3 - hexagon ((finRotate 6).symm 3))
      (hexagon (finRotate 6 3) - hexagon 3) = -1 := by
  norm_num [signedArea2, Fin.sum_univ_succ, cross, hexagon, finRotate_apply, finRotate_symm_apply]

/-- Clockwise, twice the signed area is `-10` and the turn at `(2, 1)` is `1`. -/
example : signedArea2 hexagonCW = -10 ∧
    cross (hexagonCW 3 - hexagonCW ((finRotate 6).symm 3))
      (hexagonCW (finRotate 6 3) - hexagonCW 3) = 1 := by
  norm_num [signedArea2, Fin.sum_univ_succ, cross, hexagonCW, finRotate_apply,
    finRotate_symm_apply]

/-- `(2, 1)` is an interior cusp of the counterclockwise hexagon: the neighbour `(3, 1)` at the
same height counts as no lower. -/
example : monotonePolygonDefinitions.interiorCusp hexagon 3 := by
  refine (monotonePolygonDefinitions.interiorCusp_iff hexagon 3).2
    ⟨hexagon_simple, ?_, Or.inr ?_⟩
  · norm_num [IsReflexVertex, signedArea2, Fin.sum_univ_succ, cross, hexagon, finRotate_apply,
      finRotate_symm_apply]
  · norm_num [hexagon, finRotate_apply, finRotate_symm_apply]

/-- `(2, 1)` is an interior cusp of the clockwise hexagon too. -/
example : monotonePolygonDefinitions.interiorCusp hexagonCW 3 := by
  refine (monotonePolygonDefinitions.interiorCusp_iff hexagonCW 3).2
    ⟨hexagonCW_simple, ?_, Or.inr ?_⟩
  · norm_num [IsReflexVertex, signedArea2, Fin.sum_univ_succ, cross, hexagonCW, finRotate_apply,
      finRotate_symm_apply]
  · norm_num [hexagonCW, finRotate_apply, finRotate_symm_apply]

/-- The convex corner `(3, 1)` of the hexagon, a local maximum in height among its neighbours, is
not an interior cusp: it fails the reflex test. -/
example : ¬ monotonePolygonDefinitions.interiorCusp hexagon 2 := by
  rw [monotonePolygonDefinitions.interiorCusp_iff]
  rintro ⟨-, h, -⟩
  norm_num [IsReflexVertex, signedArea2, Fin.sum_univ_succ, cross, hexagon, finRotate_apply,
    finRotate_symm_apply] at h

/-- The hexagon is `y`-monotone even with its interior cusp: from `(0, 0)`, the forward chain
of four edges has heights `0, 0, 1, 1, 2` and the backward chain of two edges has heights
`0, 2, 2`, both ending at `(2, 2)`. -/
example : monotonePolygonDefinitions.yMonotone hexagon := by
  rw [monotonePolygonDefinitions.yMonotone_iff,
    monotonePolygonDefinitions.polygonMonotone_iff _ _ _ (by simp)]
  have h5 : (-1 : Fin 6) = 5 := by decide
  have h4 : (-1 - 1 : Fin 6) = 4 := by decide
  refine ⟨hexagon_simple, 0, 4, by norm_num, by norm_num, ?_, ?_⟩
  all_goals
    refine (monotonePolygonDefinitions.chainMonotone_iff _ _ _ (by simp)).2 (Or.inl ?_)
    simp only [projectionCoordinate_vertical]
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i <;> norm_num [forwardChain, backwardChain, hexagon, finRotate_apply,
      finRotate_symm_apply, h4, h5]

/-- A straight-through vertex has turn `0`, so it fails the reflex test and is no interior cusp,
although its two neighbours are at its own height. -/
example (v : Fin 5 → ℝ × ℝ) (hv : v = ![(0, 0), (1, 0), (2, 0), (2, 2), (0, 2)]) :
    ¬ monotonePolygonDefinitions.interiorCusp v 1 := by
  rw [monotonePolygonDefinitions.interiorCusp_iff]
  rintro ⟨-, h, -⟩
  subst hv
  norm_num [IsReflexVertex, cross, finRotate_apply, finRotate_symm_apply] at h
