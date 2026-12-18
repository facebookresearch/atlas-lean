/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ProperCrossingConflictGraph

/-! Tests for the proper-crossing conflict graph: for the four endpoints of two perpendicular
diameters of the unit circle, the two diameters are adjacent, and in general two segments that
share exactly one endpoint are not adjacent. -/

namespace MathlibExtTest.Geometry.ProperCrossingConflictGraph

open MathlibExt.Geometry.ProperCrossingConflictGraphWanted EuclideanGeometry

-- Two segments sharing exactly one endpoint are not adjacent: a common interior point would make
-- the three endpoints collinear.
example (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : NonTrilinear (↑P : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (properCrossingConflictGraph P hP).1.Adj ⟨s(a, b), a, b, ha, hb, hab, rfl⟩
      ⟨s(a, c), a, c, ha, hc, hac, rfl⟩ := by
  rw [(properCrossingConflictGraph P hP).2]
  rintro ⟨-, a', b', c', d', -, -, -, -, h₁, h₂, h⟩
  have e₁ : openSegment ℝ a' b' = openSegment ℝ a b := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h₁
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, openSegment_symm]
  have e₂ : openSegment ℝ c' d' = openSegment ℝ a c := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h₂
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, openSegment_symm]
  rw [e₁, e₂] at h
  obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.1 h
  have hxa : a ≠ x := by
    rintro rfl
    exact hab (left_mem_openSegment_iff.1 hx₁)
  have hb' : b ∈ line[ℝ, a, x] :=
    (mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ a b hx₁)).collinear
      |>.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxa
  have hc' : c ∈ line[ℝ, a, x] :=
    (mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ a c hx₂)).collinear
      |>.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxa
  refine hP (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (Finset.mem_coe.2 hc) hab hbc hac ?_
  refine (collinear_insert_insert_of_mem_affineSpan_pair hb' hc').subset ?_
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
  tauto

-- The endpoints of two perpendicular diameters of the unit circle.
private noncomputable def diameterEnds : Finset (EuclideanSpace ℝ (Fin 2)) :=
  open scoped Classical in {!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]}

private theorem nonTrilinear_diameterEnds :
    NonTrilinear (↑diameterEnds : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcos : Cospherical (↑diameterEnds : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨0, 1, fun p hp => ?_⟩
    simp only [diameterEnds, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  intro x hx y hy z hz hxy hyz hxz
  refine affineIndependent_iff_not_collinear_set.1
    (Cospherical.affineIndependent_of_ne (hcos.subset ?_) hxy hxz hyz)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

-- The two diameters cross at the origin, so their vertices are adjacent.
example :
    (properCrossingConflictGraph diameterEnds nonTrilinear_diameterEnds).1.Adj
      ⟨s(!₂[1, 0], !₂[-1, 0]), !₂[1, 0], !₂[-1, 0], by simp [diameterEnds],
        by simp [diameterEnds], by norm_num, rfl⟩
      ⟨s(!₂[0, 1], !₂[0, -1]), !₂[0, 1], !₂[0, -1], by simp [diameterEnds],
        by simp [diameterEnds], by norm_num, rfl⟩ := by
  rw [(properCrossingConflictGraph _ _).2]
  refine ⟨by simp, !₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1],
    by simp [diameterEnds], by simp [diameterEnds], by simp [diameterEnds],
    by simp [diameterEnds], rfl, rfl, Set.not_disjoint_iff.2 ⟨0, ?_, ?_⟩⟩
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext i; fin_cases i <;> simp⟩
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext i; fin_cases i <;> simp⟩

end MathlibExtTest.Geometry.ProperCrossingConflictGraph
