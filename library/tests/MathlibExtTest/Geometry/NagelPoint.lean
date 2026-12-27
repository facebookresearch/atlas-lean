/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.NagelPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Tests for the Nagel point and the Nagel line

The examples apply `Affine.Triangle.nagel_point_exists` and `Affine.Triangle.nagel_line` to
an arbitrary triangle, to triangles with given side lengths, and to the right triangle with
vertices `(0, 0)`, `(3, 0)`, `(0, 4)`, whose Nagel point is `(1, 2)`.
-/

open scoped Affine EuclideanSpace

namespace MathlibExtTest.Geometry.NagelPoint

/-- The Nagel point lies on all three excircle cevians and in the closed interior, and it is
not a vertex. -/
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P) :
    ∃ N : P, (∀ i : Fin 3, N ∈ line[ℝ, t.points i, t.touchpoint {i} i]) ∧
      N ∈ t.closedInterior ∧ ∀ i, N ≠ t.points i := by
  obtain ⟨N, hline, hmem⟩ := Affine.Triangle.nagel_point_exists t
  exact ⟨N, hline, t.interior_subset_closedInterior hmem,
    fun i h => t.point_notMem_interior i (h ▸ hmem)⟩

/-- On a triangle with side lengths `a = 5`, `b = 4`, `c = 3`, the lines `AE_A` and `BE_B`
meet exactly at the affine combination of the vertices with weights `1 / 6`, `1 / 3`,
`1 / 2`, and the incenter, the centroid and the Nagel point are pairwise distinct. -/
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P)
    (ha : dist (t.points 1) (t.points 2) = 5) (hb : dist (t.points 2) (t.points 0) = 4)
    (hc : dist (t.points 0) (t.points 1) = 3) :
    let N := Finset.univ.affineCombination ℝ t.points ![1 / 6, 1 / 3, 1 / 2]
    let G := Finset.univ.centroid ℝ t.points
    (line[ℝ, t.points 0, t.touchpoint {0} 0] : Set P) ∩
        line[ℝ, t.points 1, t.touchpoint {1} 1] = {N} ∧
      t.incenter ≠ G ∧ t.incenter ≠ N ∧ G ≠ N := by
  intro N G
  obtain ⟨hmeet, -, -, -, -, -, -, -, hIG, hdist⟩ := Affine.Triangle.nagel_line t
  have hw : ![(((5 : ℝ) + 4 + 3) / 2 - 5) / ((5 + 4 + 3) / 2),
      ((5 + 4 + 3) / 2 - 4) / ((5 + 4 + 3) / 2), ((5 + 4 + 3) / 2 - 3) / ((5 + 4 + 3) / 2)] =
      ![1 / 6, 1 / 3, 1 / 2] := by
    norm_num
  simp only [ha, hb, hc, hw] at hmeet hIG hdist
  have hne : t.incenter ≠ G := fun h => by norm_num at hIG; exact hIG h
  exact ⟨hmeet, hne, hdist hne⟩

/-- In a triangle with three equal sides, the incenter, the centroid and the Nagel point
coincide. -/
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P)
    (hab : dist (t.points 1) (t.points 2) = dist (t.points 2) (t.points 0))
    (hbc : dist (t.points 2) (t.points 0) = dist (t.points 0) (t.points 1)) :
    t.incenter = Finset.univ.centroid ℝ t.points ∧
      Finset.univ.centroid ℝ t.points = Finset.univ.affineCombination ℝ t.points
        ![1 / 3, 1 / 3, 1 / 3] := by
  obtain ⟨-, -, -, -, -, -, -, hcoin, hIG, -⟩ := Affine.Triangle.nagel_line t
  have h := hcoin.mpr (hIG.mpr ⟨hab, hbc⟩)
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  funext j
  have hs : dist (t.points 0) (t.points 1) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  fin_cases j <;> simp [hab, hbc] <;> field_simp <;> ring

/-- The right triangle with vertices `(0, 0)`, `(3, 0)` and `(0, 4)` in the Euclidean plane. -/
private noncomputable def triangle345 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![0, EuclideanSpace.single 0 3, EuclideanSpace.single 1 4]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
    have hw₁ : w 1 = 0 := by simpa [Fin.sum_univ_three] using h₀
    have hw₂ : w 2 = 0 := by simpa [Fin.sum_univ_three] using h₁
    have hw₀ : w 0 = 0 := by simpa [Fin.sum_univ_three, hw₁, hw₂] using hw
    fin_cases i <;> assumption

/-- For the right triangle with vertices `A = (0, 0)`, `B = (3, 0)` and `C = (0, 4)`, the
lines `AE_A` and `BE_B` meet exactly at the Nagel point `(1, 2)`, which also lies on `CE_C`
and in the interior of the triangle. -/
example :
    let t := triangle345
    let N : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
    (line[ℝ, t.points 0, t.touchpoint {0} 0] : Set (EuclideanSpace ℝ (Fin 2))) ∩
        line[ℝ, t.points 1, t.touchpoint {1} 1] = {N} ∧
      N ∈ line[ℝ, t.points 2, t.touchpoint {2} 2] ∧ N ∈ t.interior := by
  intro t N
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
  obtain ⟨hmeet, -, hNC, -⟩ := Affine.Triangle.nagel_line t
  have hw : ![(((5 : ℝ) + 4 + 3) / 2 - 5) / ((5 + 4 + 3) / 2),
      ((5 + 4 + 3) / 2 - 4) / ((5 + 4 + 3) / 2), ((5 + 4 + 3) / 2 - 3) / ((5 + 4 + 3) / 2)] =
      ![1 / 6, 1 / 3, 1 / 2] := by
    norm_num
  have hsum : ∑ j, ![(1 : ℝ) / 6, 1 / 3, 1 / 2] j = 1 := by
    rw [Fin.sum_univ_three]
    norm_num
  have hN : Finset.univ.affineCombination ℝ t.points ![1 / 6, 1 / 3, 1 / 2] = N := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three]
    ext j
    fin_cases j
    · simp [t, N, triangle345]
    · simp [t, N, triangle345]
      norm_num
  simp only [ha, hb, hc, hw, hN] at hmeet hNC
  refine ⟨hmeet, hNC, ?_⟩
  rw [← hN, Affine.Simplex.affineCombination_mem_interior_iff hsum]
  intro i
  fin_cases i <;> norm_num

end MathlibExtTest.Geometry.NagelPoint
