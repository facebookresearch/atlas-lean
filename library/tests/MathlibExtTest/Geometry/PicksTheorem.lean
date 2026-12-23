/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PicksTheorem

/-!
# Tests for `MathlibExt.Geometry.PicksTheorem`

The lattice points of the unit square are counted from the definitions, so that Pick's theorem
gives its area `1`. A nonconvex quadrilateral is simple, so the theorem applies to it. A flat
triangle is not simple, and the empty polygon shows that the hypothesis `3 ≤ n` is needed.
-/

namespace MathlibExtTest.PicksTheorem

open MathlibExt.Geometry.PicksTheoremWanted.Geometry.PicksTheorem

-- Test section: indices are adjacent cyclically.
example : Adjacent (0 : Fin 4) 1 ∧ Adjacent (0 : Fin 4) 3 ∧ ¬Adjacent (0 : Fin 4) 2 := by
  unfold Adjacent; decide

-- Test section: the unit square.

/-- The vertices of the unit square. -/
private def square : Fin 4 → ℤ × ℤ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

private theorem square_isSimple : IsSimple (latPoly square) := by
  refine ⟨fun i => ?_, fun i j hij h => ?_, fun i => Set.Subset.antisymm ?_ ?_⟩
  · fin_cases i <;> simp [latPoly, square, toPlane]
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h'⟩
    fin_cases i <;> fin_cases j <;>
      simp_all [Adjacent, latPoly, square, toPlane, AffineMap.lineMap_apply]
  · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h'⟩
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    fin_cases i <;> simp [latPoly, square, toPlane, AffineMap.lineMap_apply] at h1 h2 ⊢ <;> linarith
  · rintro _ rfl
    exact ⟨⟨1, by simp, by simp⟩, 0, by simp, by simp⟩

private theorem mem_boundary_square (a b : ℝ) : (a, b) ∈ (latPoly square).boundary (R := ℝ) ↔
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) := by
  simp only [Polygon.boundary, Set.mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image', Set.mem_image]
  simp only [latPoly, square, toPlane]
  constructor
  · rintro (⟨t, ⟨h0, h1⟩, h⟩ | ⟨t, ⟨h0, h1⟩, h⟩ | ⟨t, ⟨h0, h1⟩, h⟩ | ⟨t, ⟨h0, h1⟩, h⟩ | h)
    all_goals simp at h
    all_goals obtain ⟨rfl, rfl⟩ := h; norm_num; constructor <;> linarith
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, rfl | rfl | rfl | rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1 - b, ⟨by linarith, by linarith⟩, by simp⟩)))
    · exact Or.inr (Or.inl ⟨b, ⟨h2, h3⟩, by simp⟩)
    · exact Or.inl ⟨a, ⟨h0, h1⟩, by simp⟩
    · exact Or.inr (Or.inr (Or.inl ⟨1 - a, ⟨by linarith, by linarith⟩, by simp⟩))

/-- A point from which some ray misses `S` is not enclosed by `S`. -/
private theorem notMem_inside {S : Set (ℝ × ℝ)} {x d : ℝ × ℝ} (hd : d ≠ 0)
    (h : ∀ r : ℝ, 0 ≤ r → x + r • d ∉ S) : x ∉ inside S := by
  rintro ⟨-, hb⟩
  have hsub : (fun r : ℝ => x + r • d) '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ x :=
    (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨0, by simp, by simp⟩ (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)
  obtain ⟨M, hM⟩ := (hb.subset hsub).exists_norm_le
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  have h1 : 0 ≤ (‖x‖ + |M| + 1) / ‖d‖ := by positivity
  have h2 := hM _ ⟨_, h1, rfl⟩
  have h3 := norm_sub_le (x + ((‖x‖ + |M| + 1) / ‖d‖) • d) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1, div_mul_cancel₀ _ hd'.ne'] at h3
  linarith [le_abs_self M]

private theorem interiorPts_square : interiorPts square = 0 := by
  rw [interiorPts, Nat.card_eq_zero]
  refine Or.inl ⟨?_⟩
  rintro ⟨⟨a, b⟩, h⟩
  have key : ∀ d : ℝ × ℝ, d ≠ 0 →
      ∃ r : ℝ, 0 ≤ r ∧ (a + r * d.1, b + r * d.2) ∈ (latPoly square).boundary (R := ℝ) := by
    intro d hd
    by_contra! hcon
    exact notMem_inside hd hcon h
  simp only [mem_boundary_square] at key
  -- outside the square, the ray away from it misses it
  have h1 : 0 ≤ a := by
    by_contra! ha
    obtain ⟨r, hr, h2, -⟩ := key (-1, 0) (by simp)
    have : (a : ℝ) < 0 := by exact_mod_cast ha
    linarith [h2.1]
  have h2 : a ≤ 1 := by
    by_contra! ha
    obtain ⟨r, hr, h2, -⟩ := key (1, 0) (by simp)
    have : (1 : ℝ) < a := by exact_mod_cast ha
    linarith [h2.2]
  have h3 : 0 ≤ b := by
    by_contra! hb
    obtain ⟨r, hr, -, h2, -⟩ := key (0, -1) (by simp)
    have : (b : ℝ) < 0 := by exact_mod_cast hb
    linarith [h2.1]
  have h4 : b ≤ 1 := by
    by_contra! hb
    obtain ⟨r, hr, -, h2, -⟩ := key (0, 1) (by simp)
    have : (1 : ℝ) < b := by exact_mod_cast hb
    linarith [h2.2]
  -- the lattice points of the closed square are on the boundary
  refine h.1 ((mem_boundary_square _ _).2 ⟨?_, ?_, ?_⟩)
  · constructor <;> assumption_mod_cast
  · constructor <;> assumption_mod_cast
  · norm_cast; omega

private theorem boundaryPts_square : boundaryPts square = 4 := by
  have h : {z : ℤ × ℤ | toPlane z ∈ (latPoly square).boundary (R := ℝ)} =
      (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) : Finset (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    refine (mem_boundary_square _ _).trans ?_
    norm_cast
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [boundaryPts, h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rfl

example : area ((latPoly square).boundary (R := ℝ)) = 1 := by
  rw [pick (by norm_num) square square_isSimple, interiorPts_square, boundaryPts_square]
  norm_num

-- Test section: a quadrilateral with a reflex angle at `(1, 1)`.

/-- The vertices of a nonconvex quadrilateral. -/
private def dart : Fin 4 → ℤ × ℤ := ![(0, 0), (3, 0), (1, 1), (0, 3)]

private theorem dart_isSimple : IsSimple (latPoly dart) := by
  refine ⟨fun i => ?_, fun i j hij h => ?_, fun i => Set.Subset.antisymm ?_ ?_⟩
  · fin_cases i <;> simp [latPoly, dart, toPlane]
  · rw [Set.disjoint_left]
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, h'⟩
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | exact h (Or.inl (by decide))
      | exact h (Or.inr (by decide))
      | (simp [latPoly, dart, toPlane, AffineMap.lineMap_apply] at h1 h2; linarith)
  · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h'⟩
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    fin_cases i <;> simp [latPoly, dart, toPlane, AffineMap.lineMap_apply] at h1 h2 ⊢ <;>
      first | linarith | (constructor <;> linarith)
  · rintro _ rfl
    exact ⟨⟨1, by simp, by simp⟩, 0, by simp, by simp⟩

example : area ((latPoly dart).boundary (R := ℝ)) =
    (interiorPts dart : ℝ) + (boundaryPts dart : ℝ) / 2 - 1 :=
  pick (by norm_num) dart dart_isSimple

-- Test section: a flat triangle is not simple, since its last two edges overlap.
example : ¬IsSimple (latPoly ![(0, 0), (1, 0), (2, 0)]) := by
  intro h
  have h1 : ((1, 0) : ℝ × ℝ) ∈ ({(2, 0)} : Set (ℝ × ℝ)) := by
    have h2 := h.2.2 1
    simp only [latPoly, toPlane] at h2
    convert h2.subset ⟨⟨0, by simp, ?_⟩, 1 / 2, by norm_num, ?_⟩ <;>
      norm_num [AffineMap.lineMap_apply]
  simp at h1

-- Test section: the empty polygon is simple, but it does not satisfy the formula.
example : ∃ v : Fin 0 → ℤ × ℤ, IsSimple (latPoly v) ∧
    area ((latPoly v).boundary (R := ℝ)) ≠ (interiorPts v : ℝ) + (boundaryPts v : ℝ) / 2 - 1 := by
  refine ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  have h1 : (latPoly (Fin.elim0 : Fin 0 → ℤ × ℤ)).boundary (R := ℝ) = ∅ := by
    simp [Polygon.boundary]
  have h2 : inside ∅ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x => notMem_inside (d := (1, 0)) (by simp) (by simp)
  simp [area, interiorPts, boundaryPts, h1, h2]

end MathlibExtTest.PicksTheorem
