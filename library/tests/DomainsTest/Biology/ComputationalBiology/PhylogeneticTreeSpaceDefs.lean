/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
import Mathlib.Tactic.NormNum

/-!
# Tests of the phylogenetic tree space definitions

Thick partitions on four leaves, the origin of tree space (the tree with no interior edge), the
nonnegativity of the distance, a geodesic and a midpoint on the real line, one step of the
iterated centroid, and the two-point case of the centroid function.
-/

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

-- With leaves `0, 1, 2, 3`, the side `{1, 2}` of the split `{1, 2} | {0, 3}` is thick.
example : IsThick 3 {1, 2} := by
  unfold IsThick
  decide

-- A single leaf is not a thick side, and a side containing the leaf `0` is not admitted.
example : ¬ IsThick 3 {1} ∧ ¬ IsThick 3 {0, 1} := by
  unfold IsThick
  decide

/-- The origin of `T_n`: the tree with no interior edge. -/
private def origin (n : ℕ) : TreeSpace n :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim, fun _ _ h => (lt_irrefl _ h).elim⟩

-- The origin lies in a common orthant with itself, at segment length `0`.
example (n : ℕ) : SameOrthant (origin n) (origin n) ∧ segmentLength (origin n) (origin n) = 0 := by
  refine ⟨fun C _ h _ => ?_, by simp [segmentLength, origin]⟩
  rcases h with h | h <;> exact (lt_irrefl _ h).elim

-- On the real line with `d a b = |b - a|`, the identity is a geodesic from `0` to `1`.
example : IsGeodesic (fun a b : ℝ => |b - a|) (fun t => t) 0 1 := by
  refine ⟨rfl, by norm_num, fun s _ t _ => abs_sub_comm t s⟩

-- `1` is the midpoint of `0` and `2` in `ℝ`, and `0` is not.
example : IsMidpoint (0 : ℝ) 2 1 ∧ ¬ IsMidpoint (0 : ℝ) 2 0 := by
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · norm_num [Real.dist_eq]
  · norm_num [Real.dist_eq]
  · have := h.1
    norm_num [Real.dist_eq] at this

-- One centroid step replaces each point by the value of `c'` on the family omitting it.
example (c' : (Fin 2 → ℝ) → ℝ) (Y : Fin 3 → ℝ) (i : Fin 3) :
    centroidStep c' Y i = c' fun j => Y (i.succAbove j) := rfl

-- The distance is nonnegative: every segmented path has nonnegative length.
example (n : ℕ) (x y : TreeSpace n) : 0 ≤ bhvDist x y := by
  unfold bhvDist
  refine Real.sInf_nonneg ?_
  rintro L ⟨k, p, -, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

-- For two points, a centroid function is one whose value is a midpoint of the two points.
example (c : (Fin 2 → ℝ) → ℝ) : IsCentroidFn 0 c ↔ ∀ Y, IsMidpoint (Y 0) (Y 1) (c Y) :=
  Iff.rfl
