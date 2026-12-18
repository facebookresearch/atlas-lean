/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.PolygonTriangulation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MathlibExt.Geometry.PolygonTriangulation

open MathlibExt.Geometry.SegmentVisibilityShared Set

/-! ### The unit square is a polygon region -/

/-- The vertices `(0, 0), (1, 0), (1, 1), (0, 1)` of the unit square, in this order. -/
private def square : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The filled unit square. -/
private def squareRegion : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private theorem edge_square_zero : edge square 0 = Icc 0 1 ×ˢ {0} := by
  have h : edge square 0 = segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 0) := by
    rw [edge, show finRotate 4 0 = 1 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_left, segment_eq_Icc zero_le_one, prod_singleton]

private theorem edge_square_one : edge square 1 = {1} ×ˢ Icc 0 1 := by
  have h : edge square 1 = segment ℝ ((1 : ℝ), (0 : ℝ)) (1, 1) := by
    rw [edge, show finRotate 4 1 = 2 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_right, segment_eq_Icc zero_le_one, singleton_prod]

private theorem edge_square_two : edge square 2 = Icc 0 1 ×ˢ {1} := by
  have h : edge square 2 = segment ℝ ((1 : ℝ), (1 : ℝ)) (0, 1) := by
    rw [edge, show finRotate 4 2 = 3 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_left, segment_symm, segment_eq_Icc zero_le_one, prod_singleton]

private theorem edge_square_three : edge square 3 = {0} ×ˢ Icc 0 1 := by
  have h : edge square 3 = segment ℝ ((0 : ℝ), (1 : ℝ)) (0, 0) := by
    rw [edge, show finRotate 4 3 = 0 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_right, segment_symm, segment_eq_Icc zero_le_one, singleton_prod]

private theorem interior_squareRegion : interior squareRegion = Ioo 0 1 ×ˢ Ioo 0 1 := by
  rw [squareRegion, interior_prod_eq, interior_Icc]

private theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private theorem isSimplePolygon_square : IsSimplePolygon square := by
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  refine ⟨by norm_num, fun i => ?_, fun i j hij => ?_⟩
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, square]
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false] at hij <;>
      refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | (simp only [edge_square_zero, edge_square_one, edge_square_two, edge_square_three]
           first
             | exact disjoint_prod.mpr (Or.inl (disjoint_singleton.mpr (by norm_num)))
             | exact disjoint_prod.mpr (Or.inr (disjoint_singleton.mpr (by norm_num)))
             | (ext ⟨x, y⟩
                simp only [square, mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff,
                  Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                constructor
                · intro hp
                  simp only [hp, and_self]
                · rintro ⟨rfl, rfl⟩
                  norm_num))

private theorem frontier_squareRegion : frontier squareRegion = ⋃ i, edge square i := by
  rw [squareRegion, frontier_prod_eq, closure_Icc, frontier_Icc zero_le_one]
  apply Subset.antisymm
  · rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rcases hy with rfl | rfl
      · exact mem_iUnion.mpr ⟨0, by rw [edge_square_zero]; exact ⟨hx, rfl⟩⟩
      · exact mem_iUnion.mpr ⟨2, by rw [edge_square_two]; exact ⟨hx, rfl⟩⟩
    · rcases hx with rfl | rfl
      · exact mem_iUnion.mpr ⟨3, by rw [edge_square_three]; exact ⟨rfl, hy⟩⟩
      · exact mem_iUnion.mpr ⟨1, by rw [edge_square_one]; exact ⟨rfl, hy⟩⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [edge_square_zero] at hi
      exact Or.inl ⟨hi.1, Or.inl hi.2⟩
    · rw [edge_square_one] at hi
      exact Or.inr ⟨Or.inr hi.1, hi.2⟩
    · rw [edge_square_two] at hi
      exact Or.inl ⟨hi.1, Or.inr hi.2⟩
    · rw [edge_square_three] at hi
      exact Or.inr ⟨Or.inl hi.1, hi.2⟩

/-- The unit square is a polygon region. -/
private theorem isPolygonRegion_square : IsPolygonRegion square squareRegion :=
  ⟨isSimplePolygon_square, isCompact_Icc.prod isCompact_Icc,
    ⟨(1 / 2, 1 / 2), by rw [interior_squareRegion]; constructor <;> constructor <;> norm_num⟩,
    frontier_squareRegion⟩

/-! ### Diagonals -/

/-- The segment from `(0, 0)` to `(1, 1)` is a diagonal of the unit square. -/
private theorem isDiagonal_zero_two :
    (diagonalAndTriangulationDefinitions square squareRegion isPolygonRegion_square).IsDiagonal
      (0, 2) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff]
  refine ⟨by decide, by simp [square], ?_⟩
  rw [interior_squareRegion]
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  simp only [square, mem_prod, mem_Ioo]
  norm_num
  exact ⟨hb, by linarith⟩

/-- The open segment of an edge of the square leaves the interior of the square. -/
private theorem not_openSegment_subset_interior (i j : Fin 4)
    (hij : (i, j) = (0, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 3) ∨ (i, j) = (0, 3)) :
    ¬ openSegment ℝ (square i) (square j) ⊆ interior squareRegion := by
  intro h
  have hm := h ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rw [interior_squareRegion] at hm
  rcases hij with hij | hij | hij | hij <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij <;>
    norm_num [square] at hm

/-- The two diagonals of the square cross at its centre, which is an endpoint of neither. -/
private theorem diagonals_cross :
    ¬ chord square (0, 2) ∩ chord square (1, 3) ⊆
      {square 0, square 2} ∩ {square 1, square 3} := by
  intro h
  have hm : ((1 : ℝ) / 2, (1 : ℝ) / 2) ∈ chord square (0, 2) ∩ chord square (1, 3) :=
    ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [square]⟩,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [square]⟩⟩
  have hv := h hm
  simp [square] at hv

/-- The segment between opposite corners of the square is a diagonal. -/
example : (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsDiagonal (0, 2) :=
  isDiagonal_zero_two

/-- An edge of the square is no diagonal: its open segment lies on the boundary. -/
example : ¬ (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsDiagonal (0, 1) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff]
  exact fun h => not_openSegment_subset_interior 0 1 (by decide) h.2.2

/-- Each diagonal is represented once, with its smaller vertex index first. -/
example : ¬ (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsDiagonal (2, 0) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff]
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-! ### Triangulations -/

/-- The diagonal set of a triangulation is maximal: the empty set is not, since the diagonal from
`(0, 0)` to `(1, 1)` can be added to it. -/
example (T : Set (Affine.Triangle ℝ (ℝ × ℝ))) : ¬ (diagonalAndTriangulationDefinitions square
    squareRegion isPolygonRegion_square).IsTriangulation ∅ T := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  rintro ⟨hmax, -⟩
  have hle := hmax.2 (y := {(0, 2)})
    ⟨fun d hd => (mem_singleton_iff.mp hd) ▸ isDiagonal_zero_two, pairwise_singleton _ _⟩
    (empty_subset _)
  exact hle (mem_singleton _)

/-- The two diagonals of the square cross at its centre, so no triangulation uses both. -/
example (T : Set (Affine.Triangle ℝ (ℝ × ℝ))) : ¬ (diagonalAndTriangulationDefinitions square
    squareRegion isPolygonRegion_square).IsTriangulation {(0, 2), (1, 3)} T := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  rintro ⟨⟨⟨-, hpair⟩, -⟩, -⟩
  exact diagonals_cross
    (hpair (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)) (by decide))

/-- The closed triangles of a triangulation cover the region, so the empty family is none. -/
example (D : Set (Fin 4 × Fin 4)) : ¬ (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsTriangulation D ∅ := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  rintro ⟨-, -, -, hcover, -⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ squareRegion := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  rw [← hcover] at h0
  simp at h0

/-! ### A triangulation of the square -/

/-- The diagonal from `(0, 0)` to `(1, 1)` alone is a maximal noncrossing set of diagonals of the
square. -/
private theorem maximal_zero_two : Maximal (fun E : Set (Fin 4 × Fin 4) =>
    (∀ d ∈ E, (diagonalAndTriangulationDefinitions square squareRegion
      isPolygonRegion_square).IsDiagonal d) ∧
      E.Pairwise (fun d e =>
        chord square d ∩ chord square e ⊆ {square d.1, square d.2} ∩ {square e.1, square e.2}))
    {(0, 2)} := by
  refine ⟨⟨fun d hd => (mem_singleton_iff.mp hd) ▸ isDiagonal_zero_two, pairwise_singleton _ _⟩,
    ?_⟩
  rintro E ⟨hdiag, hpair⟩ hsub ⟨i, j⟩ hd
  have h02 : ((0 : Fin 4), (2 : Fin 4)) ∈ E := hsub (mem_singleton _)
  have hd' := (DiagonalAndTriangulationDefinitions.diagonal_iff _ _).mp (hdiag _ hd)
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd hd'.1 (by decide)
      | exact mem_singleton _
      | exact absurd (hpair h02 hd (by decide)) diagonals_cross
      | exact absurd hd'.2.2 (not_openSegment_subset_interior _ _ (by decide))

/-- The points of a triangle in `ℝ × ℝ` whose barycentric weights lie in `I`. -/
private theorem mem_setInterior_triangle (I : Set ℝ) (t : Affine.Triangle ℝ (ℝ × ℝ))
    (p : ℝ × ℝ) : p ∈ t.setInterior I ↔ ∃ w : Fin 3 → ℝ, w 0 + w 1 + w 2 = 1 ∧ (∀ i, w i ∈ I) ∧
      w 0 • t.points 0 + w 1 • t.points 1 + w 2 • t.points 2 = p := by
  constructor
  · rintro ⟨w, hw, hI, rfl⟩
    refine ⟨w, by simpa [Fin.sum_univ_three] using hw, hI, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
  · rintro ⟨w, hw, hI, rfl⟩
    have hw' : ∑ i, w i = 1 := by simpa [Fin.sum_univ_three] using hw
    exact ⟨w, hw', hI, by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw', Fin.sum_univ_three]⟩

/-- The triangle `(0, 0), (1, 0), (1, 1)`, on or below the diagonal of the square. -/
private noncomputable def lowerTriangle : Affine.Triangle ℝ (ℝ × ℝ) :=
  ⟨![(0, 0), (1, 0), (1, 1)], by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (mem_insert _ _)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv (1, 0) (mem_insert_of_mem _ (mem_insert _ _))
    obtain ⟨s, hs⟩ := hv (1, 1) (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    have h1 : (1 : ℝ) = r * v.1 := by simpa using congrArg Prod.fst hr
    have h2 : (0 : ℝ) = r * v.2 := by simpa using congrArg Prod.snd hr
    have h3 : (1 : ℝ) = s * v.2 := by simpa using congrArg Prod.snd hs
    have hr0 : r ≠ 0 := by rintro rfl; simp at h1
    rw [(mul_eq_zero.mp h2.symm).resolve_left hr0, mul_zero] at h3
    exact one_ne_zero h3⟩

/-- The triangle `(0, 0), (1, 1), (0, 1)`, on or above the diagonal of the square. -/
private noncomputable def upperTriangle : Affine.Triangle ℝ (ℝ × ℝ) :=
  ⟨![(0, 0), (1, 1), (0, 1)], by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (mem_insert _ _)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv (1, 1) (mem_insert_of_mem _ (mem_insert _ _))
    obtain ⟨s, hs⟩ := hv (0, 1) (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    have h1 : (1 : ℝ) = r * v.1 := by simpa using congrArg Prod.fst hr
    have h2 : (0 : ℝ) = s * v.1 := by simpa using congrArg Prod.fst hs
    have h3 : (1 : ℝ) = s * v.2 := by simpa using congrArg Prod.snd hs
    have hv0 : v.1 ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact one_ne_zero h1
    rw [(mul_eq_zero.mp h2.symm).resolve_right hv0, zero_mul] at h3
    exact one_ne_zero h3⟩

private theorem closedInterior_lowerTriangle :
    lowerTriangle.closedInterior = squareRegion ∩ {p | p.2 ≤ p.1} := by
  ext ⟨x, y⟩
  rw [Affine.Simplex.closedInterior, mem_setInterior_triangle]
  constructor
  · rintro ⟨w, hw, hI, hp⟩
    simp only [lowerTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have h0 := hI 0
    have h1 := hI 1
    have h2 := hI 2
    simp only [mem_Icc] at h0 h1 h2
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    show w 2 ≤ w 1 + w 2
    linarith
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hyx⟩
    change y ≤ x at hyx
    refine ⟨![1 - x, x - y, y], by simp, fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> constructor <;> linarith
    · simp [lowerTriangle]

private theorem closedInterior_upperTriangle :
    upperTriangle.closedInterior = squareRegion ∩ {p | p.1 ≤ p.2} := by
  ext ⟨x, y⟩
  rw [Affine.Simplex.closedInterior, mem_setInterior_triangle]
  constructor
  · rintro ⟨w, hw, hI, hp⟩
    simp only [upperTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have h0 := hI 0
    have h1 := hI 1
    have h2 := hI 2
    simp only [mem_Icc] at h0 h1 h2
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    show w 1 ≤ w 1 + w 2
    linarith
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
    change x ≤ y at hxy
    refine ⟨![1 - y, x, y - x], by simp, fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> constructor <;> linarith
    · simp [upperTriangle]

private theorem interior_lowerTriangle_subset : lowerTriangle.interior ⊆ {p | p.2 < p.1} := by
  intro p hp
  obtain ⟨w, -, hI, rfl⟩ := (mem_setInterior_triangle _ _ _).mp hp
  have h1 := (hI 1).1
  show (w 0 • ((0 : ℝ), (0 : ℝ)) + w 1 • ((1 : ℝ), (0 : ℝ)) + w 2 • ((1 : ℝ), (1 : ℝ))).2 <
    (w 0 • ((0 : ℝ), (0 : ℝ)) + w 1 • ((1 : ℝ), (0 : ℝ)) + w 2 • ((1 : ℝ), (1 : ℝ))).1
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add]
  linarith

private theorem interior_upperTriangle_subset : upperTriangle.interior ⊆ {p | p.1 < p.2} := by
  intro p hp
  obtain ⟨w, -, hI, rfl⟩ := (mem_setInterior_triangle _ _ _).mp hp
  have h2 := (hI 2).1
  show (w 0 • ((0 : ℝ), (0 : ℝ)) + w 1 • ((1 : ℝ), (1 : ℝ)) + w 2 • ((0 : ℝ), (1 : ℝ))).1 <
    (w 0 • ((0 : ℝ), (0 : ℝ)) + w 1 • ((1 : ℝ), (1 : ℝ)) + w 2 • ((0 : ℝ), (1 : ℝ))).2
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add]
  linarith

/-- A point on the line `y = x` is not interior to the half-plane `y ≤ x`. -/
private theorem notMem_interior_of_eq {q : ℝ × ℝ} (hq : q.2 = q.1) :
    q ∉ interior {p : ℝ × ℝ | p.2 ≤ p.1} := by
  intro h
  have hc : Filter.Tendsto (fun ε : ℝ => (q.1, q.2 + ε)) (nhds 0) (nhds q) := by
    have : Continuous (fun ε : ℝ => (q.1, q.2 + ε)) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ε, hεS, hε⟩ := (((hc.mono_left nhdsWithin_le_nhds).eventually
    (mem_interior_iff_mem_nhds.mp h)).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  have h1 : q.2 + ε ≤ q.1 := hεS
  have h2 : (0 : ℝ) < ε := hε
  linarith

private theorem closure_squareRegion : closure squareRegion = squareRegion :=
  (isClosed_Icc.prod isClosed_Icc).closure_eq

/-- Every point of the square with `y = x` lies on the diagonal from `(0, 0)` to `(1, 1)`. -/
private theorem mem_chord_zero_two {p : ℝ × ℝ} (hp : p ∈ squareRegion) (hq : p.2 = p.1) :
    p ∈ chord square (0, 2) := by
  obtain ⟨⟨hx0, hx1⟩, -⟩ := hp
  refine ⟨1 - p.1, p.1, by linarith, hx0, by ring, ?_⟩
  ext <;> simp [square, hq]

private theorem frontier_triangles :
    frontier lowerTriangle.closedInterior ∪ frontier upperTriangle.closedInterior =
      (⋃ i, edge square i) ∪ chord square (0, 2) := by
  have hnot : ∀ q ∈ ⋃ i, edge square i, q ∉ interior squareRegion := by
    intro q hq hi
    rw [← frontier_squareRegion] at hq
    exact hq.2 hi
  apply Subset.antisymm
  · rw [closedInterior_lowerTriangle, closedInterior_upperTriangle]
    refine union_subset ((frontier_inter_subset _ _).trans ?_)
      ((frontier_inter_subset _ _).trans ?_)
    · rintro p (⟨hp, -⟩ | ⟨hp, hq⟩)
      · exact Or.inl (frontier_squareRegion ▸ hp)
      · rw [closure_squareRegion] at hp
        exact Or.inr (mem_chord_zero_two hp
          (frontier_le_subset_eq continuous_snd continuous_fst hq))
    · rintro p (⟨hp, -⟩ | ⟨hp, hq⟩)
      · exact Or.inl (frontier_squareRegion ▸ hp)
      · rw [closure_squareRegion] at hp
        exact Or.inr (mem_chord_zero_two hp
          (frontier_le_subset_eq continuous_fst continuous_snd hq).symm)
  · refine union_subset (iUnion_subset fun i => ?_) ?_
    · intro q hq
      have hq' : q ∈ ⋃ i, edge square i := mem_iUnion.mpr ⟨i, hq⟩
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · refine Or.inl ⟨subset_closure ?_, fun hi => hnot q hq' ?_⟩
        · rw [edge_square_zero] at hq
          rw [closedInterior_lowerTriangle]
          exact ⟨⟨hq.1, by rw [hq.2]; exact ⟨le_rfl, zero_le_one⟩⟩, by
            show q.2 ≤ q.1; rw [hq.2]; exact hq.1.1⟩
        · rw [closedInterior_lowerTriangle] at hi
          exact interior_mono inter_subset_left hi
      · refine Or.inl ⟨subset_closure ?_, fun hi => hnot q hq' ?_⟩
        · rw [edge_square_one] at hq
          rw [closedInterior_lowerTriangle]
          exact ⟨⟨by rw [hq.1]; exact ⟨zero_le_one, le_rfl⟩, hq.2⟩, by
            show q.2 ≤ q.1; rw [hq.1]; exact hq.2.2⟩
        · rw [closedInterior_lowerTriangle] at hi
          exact interior_mono inter_subset_left hi
      · refine Or.inr ⟨subset_closure ?_, fun hi => hnot q hq' ?_⟩
        · rw [edge_square_two] at hq
          rw [closedInterior_upperTriangle]
          exact ⟨⟨hq.1, by rw [hq.2]; exact ⟨zero_le_one, le_rfl⟩⟩, by
            show q.1 ≤ q.2; rw [hq.2]; exact hq.1.2⟩
        · rw [closedInterior_upperTriangle] at hi
          exact interior_mono inter_subset_left hi
      · refine Or.inr ⟨subset_closure ?_, fun hi => hnot q hq' ?_⟩
        · rw [edge_square_three] at hq
          rw [closedInterior_upperTriangle]
          exact ⟨⟨by rw [hq.1]; exact ⟨le_rfl, zero_le_one⟩, hq.2⟩, by
            show q.1 ≤ q.2; rw [hq.1]; exact hq.2.1⟩
        · rw [closedInterior_upperTriangle] at hi
          exact interior_mono inter_subset_left hi
    · rintro q ⟨a, b, ha, hb, hab, rfl⟩
      have hq2 : (a • square 0 + b • square 2).2 = (a • square 0 + b • square 2).1 := by
        simp [square]
      refine Or.inl ⟨subset_closure ?_, fun hi => notMem_interior_of_eq hq2 ?_⟩
      · rw [closedInterior_lowerTriangle]
        refine ⟨?_, le_of_eq hq2⟩
        simp only [square, Matrix.cons_val_zero, Matrix.cons_val, Prod.smul_mk, smul_eq_mul,
          mul_zero, mul_one, Prod.mk_add_mk, zero_add, squareRegion, mem_prod, mem_Icc]
        exact ⟨⟨hb, by linarith⟩, ⟨hb, by linarith⟩⟩
      · rw [closedInterior_lowerTriangle] at hi
        exact interior_mono inter_subset_right hi

/-- The diagonal from `(0, 0)` to `(1, 1)` and the two triangles it separates form a triangulation
of the square. -/
example : (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsTriangulation {(0, 2)} {lowerTriangle, upperTriangle} := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  refine ⟨maximal_zero_two, toFinite _, ?_, ?_, ?_, ?_⟩
  · rintro t ht p ⟨k, rfl⟩
    rcases ht with rfl | rfl <;> fin_cases k
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rw [biUnion_insert, biUnion_singleton, closedInterior_lowerTriangle,
      closedInterior_upperTriangle, ← inter_union_distrib_left, inter_eq_left]
    exact fun p _ => le_total p.2 p.1
  · refine pairwise_pair.mpr fun _ => ⟨?_, ?_⟩
    · refine disjoint_left.mpr fun p h1 h2 => ?_
      have a : p.2 < p.1 := interior_lowerTriangle_subset h1
      have b : p.1 < p.2 := interior_upperTriangle_subset h2
      exact lt_asymm a b
    · refine disjoint_left.mpr fun p h2 h1 => ?_
      have a : p.2 < p.1 := interior_lowerTriangle_subset h1
      have b : p.1 < p.2 := interior_upperTriangle_subset h2
      exact lt_asymm a b
  · rw [biUnion_insert, biUnion_singleton, biUnion_singleton]
    exact frontier_triangles

/-! ### The construction for any set -/

/-- At a polygon region, the predicates are those of the construction for any set. -/
example : diagonalAndTriangulationDefinitions square squareRegion isPolygonRegion_square =
    diagonalAndTriangulationDefinitionsOfCriteria square squareRegion :=
  rfl

/-- The whole plane is no polygon region, since it is not compact. -/
example : ¬ IsPolygonRegion square univ :=
  fun h => noncompact_univ (ℝ × ℝ) h.2.1

/-- For the whole plane, the construction still applies, and an edge of the square is a diagonal. -/
example : (diagonalAndTriangulationDefinitionsOfCriteria square univ).IsDiagonal (0, 1) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff, interior_univ]
  exact ⟨by decide, by simp [square], subset_univ _⟩

end MathlibExt.Geometry.PolygonTriangulation
