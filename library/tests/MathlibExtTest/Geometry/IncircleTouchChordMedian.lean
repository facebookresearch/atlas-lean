/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.IncircleTouchChordMedian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

/-!
# Tests for touch chord, inradius and median concurrency

The concurrency theorem has a unique common point for every nondegenerate triangle
in a two-dimensional real Euclidean affine space.

## Main results

* `MathlibExtTest.Geometry.IncircleTouchChordMedian.concurrency_unique` strengthens
  concurrency to uniqueness. Concrete examples check a right isosceles triangle
  with adjacent sides of length 2 and a right triangle with adjacent sides of
  lengths 3 and 4.
-/

open scoped Affine EuclideanSpace

namespace MathlibExtTest.Geometry.IncircleTouchChordMedian

private theorem vertex_notMem_touchChord
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (t : Affine.Triangle ℝ P) :
    t.points 0 ∉ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] := by
  have hF : t.touchpoint ∅ 2 ∈ line[ℝ, t.points 0, t.points 1] :=
    AffineSubspace.mem_of_wbtw (t.sbtw_touchpoint_empty
      (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)).wbtw
        (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
  have hE : t.touchpoint ∅ 1 ∉ line[ℝ, t.points 0, t.points 1] := by
    convert t.touchpoint_empty_notMem_affineSpan_of_ne
      (i := 1) (j := 2) (by decide) using 1
    rw [Affine.Simplex.range_faceOpposite_points]
    have hi : ({2}ᶜ : Set (Fin 3)) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    rw [hi, Set.image_pair]
  intro hA
  have h₀ := affineSpan_pair_eq_of_left_mem_of_ne hA (t.touchpoint_empty_ne_point 2 0).symm
  have h₁ := affineSpan_pair_eq_of_right_mem_of_ne hF (t.touchpoint_empty_ne_point 2 0)
  apply hE
  rw [← h₁, h₀]
  exact left_mem_affineSpan_pair ..

/-- `MathlibExtTest.Geometry.IncircleTouchChordMedian.concurrency_unique` strengthens
the concurrency theorem to existence of a unique common point. -/
public theorem concurrency_unique
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (t : Affine.Triangle ℝ P) :
    ∃! N : P,
      N ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] ∧
      N ∈ line[ℝ, t.touchpoint ∅ 0, t.incenter] ∧
      N ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)] := by
  obtain ⟨N, hN⟩ := t.touchChord_inradius_median_concur
  refine ⟨N, hN, ?_⟩
  intro Q hQ
  by_contra hQN
  have h₀ := affineSpan_pair_eq_of_mem_of_mem_of_ne hQ.1 hN.1 hQN
  have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne hQ.2.2 hN.2.2 hQN
  apply vertex_notMem_touchChord t
  rw [← h₀, h₁]
  exact left_mem_affineSpan_pair ..

private noncomputable def axisTriangle (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![0, EuclideanSpace.single 0 x, EuclideanSpace.single 1 y]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
    have hw₁ : w 1 = 0 := by simpa [Fin.sum_univ_three, hx] using h₀
    have hw₂ : w 2 = 0 := by simpa [Fin.sum_univ_three, hy] using h₁
    have hw₀ : w 0 = 0 := by simpa [Fin.sum_univ_three, hw₁, hw₂] using hw
    fin_cases i <;> assumption

example :
    let t := axisTriangle 2 2 (by norm_num) (by norm_num)
    dist (t.points 0) (t.points 1) = dist (t.points 0) (t.points 2) ∧
      ∃! N : EuclideanSpace ℝ (Fin 2),
        N ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] ∧
        N ∈ line[ℝ, t.touchpoint ∅ 0, t.incenter] ∧
        N ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)] := by
  refine ⟨?_, concurrency_unique _⟩
  simp [axisTriangle, dist_eq_norm, PiLp.norm_single]

example :
    let t := axisTriangle 3 4 (by norm_num) (by norm_num)
    dist (t.points 0) (t.points 1) ≠ dist (t.points 0) (t.points 2) ∧
      ∃! N : EuclideanSpace ℝ (Fin 2),
        N ∈ line[ℝ, t.touchpoint ∅ 1, t.touchpoint ∅ 2] ∧
        N ∈ line[ℝ, t.touchpoint ∅ 0, t.incenter] ∧
        N ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)] := by
  refine ⟨?_, concurrency_unique _⟩
  norm_num [axisTriangle, dist_eq_norm, PiLp.norm_single]

/-- For the right triangle with vertices `(0, 0)`, `(3, 0)` and `(0, 4)`, whose sides opposite
the vertices have lengths `5`, `4` and `3`, the incenter weights are `5 / 12`, `1 / 3` and
`1 / 4`. -/
example :
    (axisTriangle 3 4 (by norm_num) (by norm_num)).excenterWeights ∅ =
      ![5 / 12, 1 / 3, 1 / 4] := by
  set t := axisTriangle 3 4 (by norm_num) (by norm_num)
  have ha : dist (t.points 1) (t.points 2) = 5 := by
    change dist (EuclideanSpace.single 0 (3 : ℝ) : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 4) = 5
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hb : dist (t.points 2) (t.points 0) = 4 := by
    change dist (EuclideanSpace.single 1 (4 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 4
    simp [dist_eq_norm, PiLp.norm_single]
  have hc : dist (t.points 0) (t.points 1) = 3 := by
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 3) = 3
    simp [dist_eq_norm, PiLp.norm_single]
  rw [Affine.Triangle.excenterWeights_empty_eq, ha, hb, hc]
  norm_num

end MathlibExtTest.Geometry.IncircleTouchChordMedian
