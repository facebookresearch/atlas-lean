/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.WellSeparatedPairDistances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for distances within a well-separated pair

On the line, the sets $\{-1, 1\}$ and $\{3, 5\}$ lie in the balls of radius $1$ around $0$ and
$4$, any two points of which, one in each ball, are at distance at least $2$, so the sets are
$2$-well separated. For $x = 1$, $x' = -1$, $y = 3$ and $y' = 5$, both bounds hold with equality:
$|x - x'| = 2$ is $2/2$ times $|x - y| = 2$, and $|x' - y'| = 6$ is $1 + 4/2$ times $|x - y|$. So
neither factor can be lowered for this separation.
-/

namespace CSLibExtTest.Algorithms.Lean.Geometry.WellSeparatedPairDistances

open Cslib.Algorithms.Lean.Geometry

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private noncomputable def pt (x : ℝ) : Line := WithLp.toLp 2 (fun _ => x)

private theorem dist_pt (x y : ℝ) : dist (pt x) (pt y) = |x - y| := by
  simp [EuclideanSpace.dist_eq, pt, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem norm_sub_pt (x y : ℝ) : ‖pt x - pt y‖ = |x - y| := by
  rw [← dist_eq_norm, dist_pt]

private theorem pt_inj {x y : ℝ} : pt x = pt y ↔ x = y :=
  ⟨fun e => congrArg (fun p : Line => p 0) e, congrArg pt⟩

-- The sets {-1, 1} and {3, 5} are 2-well separated, with the balls of radius 1 around 0 and 4.
private theorem separated : IsWellSeparatedPair 2 {pt (-1), pt 1} {pt 3, pt 5} := by
  refine ⟨by norm_num, ?_, pt 0, pt 4, 1, by norm_num, ?_, ?_, ?_⟩
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, pt_inj]
    norm_num
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [Metric.mem_closedBall, dist_pt]
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [Metric.mem_closedBall, dist_pt]
  · intro x hx y hy
    have hx' := Metric.mem_closedBall'.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    have h := dist_triangle4 (pt 0) x y (pt 4)
    norm_num [dist_pt] at h ⊢
    linarith

-- The theorem gives both bounds for these points.
example : ‖pt 1 - pt (-1)‖ ≤ 2 / 2 * ‖pt 1 - pt 3‖ ∧
    ‖pt (-1) - pt 5‖ ≤ (1 + 4 / 2) * ‖pt 1 - pt 3‖ :=
  separated.norm_sub_le_mul_norm_sub (by simp) (by simp) (by simp) (by simp)

-- Both bounds hold with equality.
example : ‖pt 1 - pt (-1)‖ = 2 / 2 * ‖pt 1 - pt 3‖ ∧
    ‖pt (-1) - pt 5‖ = (1 + 4 / 2) * ‖pt 1 - pt 3‖ := by
  simp only [norm_sub_pt]
  norm_num

end CSLibExtTest.Algorithms.Lean.Geometry.WellSeparatedPairDistances
