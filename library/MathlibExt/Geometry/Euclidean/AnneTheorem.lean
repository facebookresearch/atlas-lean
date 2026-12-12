/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import MathlibExt.Geometry.TwoD

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anne's theorem

The equality of the two alternating sums of triangle areas in a convex quadrilateral
characterizes its diagonal midpoint line, unless the midpoints coincide.
-/

public section

open scoped EuclideanSpace

namespace EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def det₂ (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma area_eq_det₂ (P U V : Plane) :
    orientedTriangleArea P U V = det₂ (U - P) (V - P) / 2 := by
  rw [orientedTriangleArea_eq_det]
  simp [Matrix.det_fin_three, det₂, PiLp.sub_apply]
  ring

private lemma det₂_isLinearMap (v : Plane) : IsLinearMap ℝ (fun u : Plane => det₂ u v) := by
  constructor
  · intro x y
    simp only [det₂, PiLp.add_apply]
    ring
  · intro r x
    simp only [det₂, PiLp.smul_apply, smul_eq_mul]
    ring

-- The quadratic term in P cancels, leaving a constant plus a linear functional.
private lemma edge_det_eq_add (U V P : Plane) :
    det₂ (U - P) (V - P) = det₂ U V + det₂ P (U - V) := by
  simp only [det₂, PiLp.sub_apply]
  ring

private lemma convex_edge_halfSpaces (U V : Plane) :
    Convex ℝ {P : Plane | 0 ≤ det₂ (U - P) (V - P)} ∧
      Convex ℝ {P : Plane | det₂ (U - P) (V - P) ≤ 0} := by
  have hlin := det₂_isLinearMap (U - V)
  constructor
  · have hset : {P : Plane | 0 ≤ det₂ (U - P) (V - P)} =
        {P : Plane | -det₂ U V ≤ det₂ P (U - V)} := by
      ext P
      simp only [Set.mem_ofPred_eq, edge_det_eq_add]
      constructor <;> intro h <;> linarith only [h]
    rw [hset]
    exact convex_halfSpace_ge hlin _
  · have hset : {P : Plane | det₂ (U - P) (V - P) ≤ 0} =
        {P : Plane | det₂ P (U - V) ≤ -det₂ U V} := by
      ext P
      simp only [Set.mem_ofPred_eq, edge_det_eq_add]
      constructor <;> intro h <;> linarith only [h]
    rw [hset]
    exact convex_halfSpace_le hlin _

private lemma edge_sign_on_hull {U V P : Plane} {S : Set Plane} {d : ℝ}
    (hP : P ∈ convexHull ℝ S)
    (hf : ∀ Q ∈ S, ∃ k : ℝ, 0 ≤ k ∧ det₂ (U - Q) (V - Q) = k * d) :
    (0 ≤ d → 0 ≤ det₂ (U - P) (V - P)) ∧ (d ≤ 0 → det₂ (U - P) (V - P) ≤ 0) := by
  constructor
  · intro hd
    have hS : S ⊆ {Q : Plane | 0 ≤ det₂ (U - Q) (V - Q)} := by
      intro Q hQ
      obtain ⟨k, hk, hdet⟩ := hf Q hQ
      change 0 ≤ det₂ (U - Q) (V - Q)
      rw [hdet]
      exact mul_nonneg hk hd
    exact convexHull_min hS (convex_edge_halfSpaces U V).1 hP
  · intro hd
    have hS : S ⊆ {Q : Plane | det₂ (U - Q) (V - Q) ≤ 0} := by
      intro Q hQ
      obtain ⟨k, hk, hdet⟩ := hf Q hQ
      change det₂ (U - Q) (V - Q) ≤ 0
      rw [hdet]
      exact mul_nonpos_of_nonneg_of_nonpos hk hd
    exact convexHull_min hS (convex_edge_halfSpaces U V).2 hP

private lemma diagonal_sub_lineMap (U V : Plane) (t : ℝ) :
    U - AffineMap.lineMap U V t = (-t) • (V - U) ∧
      V - AffineMap.lineMap U V t = (1 - t) • (V - U) := by
  rw [AffineMap.lineMap_apply_module']
  constructor <;> apply PiLp.ext <;> intro i <;>
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma det₂_translate (U V Q X : Plane) :
    det₂ (U - Q) (V - Q) = det₂ ((U - X) - (Q - X)) ((V - X) - (Q - X)) := by
  simp only [det₂, PiLp.sub_apply]
  ring

private lemma area_sign_of_crossing {A B C D X P : Plane}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hP : P ∈ convexHull ℝ ({A, B, C, D} : Set Plane)) :
    (0 ≤ det₂ (C - A) (D - B) → 0 ≤ orientedTriangleArea P A B) ∧
      (det₂ (C - A) (D - B) ≤ 0 → orientedTriangleArea P A B ≤ 0) := by
  obtain ⟨⟨t, ht, htX⟩, _⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hAC
  obtain ⟨⟨s, hs, hsX⟩, _⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hBD
  let u := C - A
  let v := D - B
  -- Express each corner relative to the intersection of the diagonals.
  obtain ⟨hA, hC⟩ : A - X = (-t) • u ∧ C - X = (1 - t) • u := by
    rw [← htX]
    exact diagonal_sub_lineMap A C t
  obtain ⟨hB, hD⟩ : B - X = (-s) • v ∧ D - X = (1 - s) • v := by
    rw [← hsX]
    exact diagonal_sub_lineMap B D s
  have hdetC : det₂ (A - C) (B - C) = s * det₂ u v := by
    rw [det₂_translate A B C X, hA, hB, hC]
    simp only [det₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdetD : det₂ (A - D) (B - D) = t * det₂ u v := by
    rw [det₂_translate A B D X, hA, hB, hD]
    simp only [det₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hf : ∀ Q ∈ ({A, B, C, D} : Set Plane),
      ∃ k : ℝ, 0 ≤ k ∧ det₂ (A - Q) (B - Q) = k * det₂ u v := by
    intro Q hQ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, by simp [det₂]⟩
    · exact ⟨0, le_rfl, by simp [det₂]⟩
    · exact ⟨s, hs.1.le, hdetC⟩
    · exact ⟨t, ht.1.le, hdetD⟩
  have hsign := edge_sign_on_hull hP hf
  rw [area_eq_det₂]
  exact ⟨fun hd => div_nonneg (hsign.1 hd) zero_le_two,
    fun hd => div_nonpos_of_nonpos_of_nonneg (hsign.2 hd) zero_le_two⟩

-- Cycling the vertices preserves both the region and the diagonal determinant.
private lemma rotate_vertices (A B C D : Plane) :
    ({B, C, D, A} : Set Plane) = {A, B, C, D} := by
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  calc
    (P = B ∨ P = C ∨ P = D ∨ P = A) ↔ ((P = B ∨ P = C ∨ P = D) ∨ P = A) := by
      simp only [or_assoc]
    _ ↔ (P = A ∨ P = B ∨ P = C ∨ P = D) := or_comm

private lemma rotate_diagonal_det (A B C D : Plane) :
    det₂ (D - B) (A - C) = det₂ (C - A) (D - B) := by
  simp only [det₂, PiLp.sub_apply]
  ring

-- Signed factorization from Dergiades–Christodoulou, Lemma 1.
private lemma signed_balance (A B C D P : Plane) :
    orientedTriangleArea P A B + orientedTriangleArea P C D -
        (orientedTriangleArea P B C + orientedTriangleArea P D A) =
      2 * det₂ (midpoint ℝ A C - P) (midpoint ℝ B D - P) := by
  simp only [area_eq_det₂, midpoint_eq_smul_add, invOf_eq_inv, det₂, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det₂_eq_zero_iff_smul {u v : Plane} (hv : v ≠ 0) :
    det₂ u v = 0 ↔ ∃ r : ℝ, r • v = u := by
  constructor
  · intro h
    have heq : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp h
    by_cases hv₀ : v 0 = 0
    · have hv₁ : v 1 ≠ 0 := by
        intro hv₁
        apply hv
        apply PiLp.ext
        intro i
        fin_cases i
        · simpa using hv₀
        · simpa using hv₁
      have hu₀ : u 0 = 0 := by
        rw [hv₀, mul_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_right hv₁
      refine ⟨u 1 / v 1, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · simp [hv₀, hu₀]
      · change u 1 / v 1 * v 1 = u 1
        exact div_mul_cancel₀ _ hv₁
    · refine ⟨u 0 / v 0, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · change u 0 / v 0 * v 0 = u 0
        exact div_mul_cancel₀ _ hv₀
      · change u 0 / v 0 * v 1 = u 1
        rw [div_mul_eq_mul_div]
        exact (div_eq_iff hv₀).2 heq
  · rintro ⟨r, hr⟩
    rw [← hr]
    simp only [det₂, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma det₂_eq_zero_iff {M N P : Plane} :
    det₂ (M - P) (N - P) = 0 ↔ M = N ∨ P ∈ affineSpan ℝ ({M, N} : Set Plane) := by
  by_cases hMN : M = N
  · subst N
    simp [det₂, mul_comm]
  have hdet : det₂ (M - P) (N - P) = -det₂ (P - M) (N - M) := by
    simp only [det₂, PiLp.sub_apply]
    ring
  have hparam (r : ℝ) : AffineMap.lineMap M N r = P ↔ r • (N - M) = P - M := by
    rw [AffineMap.lineMap_apply_module']
    exact eq_sub_iff_add_eq.symm
  rw [or_iff_right hMN, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [hparam, hdet, neg_eq_zero]
  exact det₂_eq_zero_iff_smul (sub_ne_zero.mpr (Ne.symm hMN))

/-- **Anne's theorem.** Suppose `X` is strictly between the endpoints of each of the diagonals
`AC` and `BD`, and `P` is in the convex hull of `A`, `B`, `C`, `D`. The sum of the ordinary areas
of `PAB` and `PCD` equals that of `PBC` and `PDA` if and only if the diagonal midpoints `M` and `N`
coincide or `P` lies in their affine span. If the midpoints are distinct, this is the line `MN`.
If they coincide, as in a parallelogram, the area equality holds throughout the hull.

Ordinary area is the absolute value of `EuclideanGeometry.orientedTriangleArea`, allowing zero
on the boundary. The signed factorization follows Dergiades and Christodoulou, *The two incenters
of an arbitrary convex quadrilateral*, Lemma 1, equations (3)–(4)
([arXiv:1712.02207v1](https://arxiv.org/abs/1712.02207v1)). The passage to ordinary areas uses the
common sign of the four oriented areas on the closed hull, derived from the diagonal crossing. -/
theorem anne_theorem {A B C D X P : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D) (hP : P ∈ convexHull ℝ {A, B, C, D}) :
    let M := midpoint ℝ A C
    let N := midpoint ℝ B D
    |orientedTriangleArea P A B| + |orientedTriangleArea P C D| =
      |orientedTriangleArea P B C| + |orientedTriangleArea P D A| ↔
      M = N ∨ P ∈ affineSpan ℝ {M, N} := by
  intro M N
  have hline :
      (orientedTriangleArea P A B + orientedTriangleArea P C D =
        orientedTriangleArea P B C + orientedTriangleArea P D A) ↔
      M = N ∨ P ∈ affineSpan ℝ {M, N} := by
    rw [← sub_eq_zero, signed_balance, mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact det₂_eq_zero_iff
  rw [← hline]
  have hP₁ : P ∈ convexHull ℝ ({B, C, D, A} : Set Plane) := by
    rwa [rotate_vertices A B C D]
  have hP₂ : P ∈ convexHull ℝ ({C, D, A, B} : Set Plane) := by
    rwa [rotate_vertices B C D A]
  have hP₃ : P ∈ convexHull ℝ ({D, A, B, C} : Set Plane) := by
    rwa [rotate_vertices C D A B]
  have hCA : Sbtw ℝ C X A := sbtw_comm.mp hAC
  have hDB : Sbtw ℝ D X B := sbtw_comm.mp hBD
  have hAB := area_sign_of_crossing hAC hBD hP
  have hBC := area_sign_of_crossing hBD hCA hP₁
  have hCD := area_sign_of_crossing hCA hDB hP₂
  have hDA := area_sign_of_crossing hDB hAC hP₃
  rw [rotate_diagonal_det A B C D] at hBC
  rw [rotate_diagonal_det B C D A, rotate_diagonal_det A B C D] at hCD
  rw [rotate_diagonal_det C D A B, rotate_diagonal_det B C D A,
    rotate_diagonal_det A B C D] at hDA
  by_cases hd : 0 ≤ det₂ (C - A) (D - B)
  · rw [abs_of_nonneg (hAB.1 hd), abs_of_nonneg (hCD.1 hd),
      abs_of_nonneg (hBC.1 hd), abs_of_nonneg (hDA.1 hd)]
  · have hd' : det₂ (C - A) (D - B) ≤ 0 := le_of_not_ge hd
    rw [abs_of_nonpos (hAB.2 hd'), abs_of_nonpos (hCD.2 hd'),
      abs_of_nonpos (hBC.2 hd'), abs_of_nonpos (hDA.2 hd')]
    constructor <;> intro h <;> linarith only [h]

end EuclideanGeometry
