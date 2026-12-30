/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Sphere.SecondInter

namespace MetaMathlibExt

open scoped EuclideanSpace

@[expose] public section

private noncomputable local instance : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  ⟨Module.Basis.orientation <| PiLp.basisFun 2 _ _⟩

private theorem miquel_aux_span_symm (P Q : EuclideanSpace ℝ (Fin 2)) :
    affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({Q, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
  AffineSubspace.affineSpan_pair_comm

private theorem miquel_aux_swap_mem {X P Q : EuclideanSpace ℝ (Fin 2)}
    (h : X ∈ affineSpan ℝ ({P, Q} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X ∈ affineSpan ℝ ({Q, P} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rwa [miquel_aux_span_symm] at h

private theorem miquel_aux_inter {P Q R X : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬ Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))))
    (h1 : X ∈ affineSpan ℝ ({Q, R} : Set (EuclideanSpace ℝ (Fin 2))))
    (h2 : X ∈ affineSpan ℝ ({R, P} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X = R := by
  by_contra hXR
  have hQRX : Collinear ℝ ({X, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair h1
  have hRPX : Collinear ℝ ({X, R, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair h2
  have hQ : Q ∈ affineSpan ℝ ({R, X} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hQRX.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Ne.symm hXR)
  have hP : P ∈ affineSpan ℝ ({R, X} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hRPX.mem_affineSpan_of_mem_of_ne (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Ne.symm hXR)
  have hQRX' : Collinear ℝ ({Q, R, X} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (collinear_insert_iff_of_mem_affineSpan hQ).mpr (collinear_pair ℝ _ _)
  have hPmem : P ∈ affineSpan ℝ (insert Q ({R, X} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Set.mem_of_mem_of_subset hP
      (SetLike.coe_subset_coe.mpr (affineSpan_mono ℝ (Set.subset_insert Q {R, X})))
  have hPQRX : Collinear ℝ (insert P (insert Q ({R, X} : Set (EuclideanSpace ℝ (Fin 2))))) :=
    (collinear_insert_iff_of_mem_affineSpan hPmem).mpr hQRX'
  have hsub : ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      insert P (insert Q ({R, X} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    tauto
  exact hABC (Collinear.subset hsub hPQRX)

private theorem miquel_aux_noncoll {P Q R X Y : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬ Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))))
    (hX : X ∈ affineSpan ℝ ({Q, R} : Set (EuclideanSpace ℝ (Fin 2))))
    (hY : Y ∈ affineSpan ℝ ({R, P} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXR : X ≠ R) (hYR : Y ≠ R) :
    ¬ Collinear ℝ ({R, X, Y} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hC
  have hXRY : X ∈ affineSpan ℝ ({R, Y} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hC.mem_affineSpan_of_mem_of_ne (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Ne.symm hYR)
  have hsubYX : ({R, Y} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ↑(affineSpan ℝ ({R, P} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Set.insert_subset_iff.mpr
      ⟨left_mem_affineSpan_pair _ _ _, Set.singleton_subset_iff.mpr hY⟩
  have hle : affineSpan ℝ ({R, Y} : Set (EuclideanSpace ℝ (Fin 2))) ≤
      affineSpan ℝ ({R, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_le.mpr hsubYX
  have hXRP : X ∈ affineSpan ℝ ({R, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
    Set.mem_of_mem_of_subset hXRY (SetLike.coe_subset_coe.mpr hle)
  exact hXR (miquel_aux_inter hABC hX hXRP)

private theorem miquel_aux_trisum {X Y Z : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X) :
    (2 : ℤ) • EuclideanGeometry.oangle X Y Z + (2 : ℤ) • EuclideanGeometry.oangle Y Z X +
      (2 : ℤ) • EuclideanGeometry.oangle Z X Y = 0 := by
  have hp : X -ᵥ Y ≠ 0 := vsub_ne_zero.mpr hXY
  have hq : Y -ᵥ Z ≠ 0 := vsub_ne_zero.mpr hYZ
  have hr : Z -ᵥ X ≠ 0 := vsub_ne_zero.mpr hZX
  have e1 : EuclideanGeometry.oangle X Y Z =
      Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Z -ᵥ Y) := rfl
  have e2 : EuclideanGeometry.oangle Y Z X =
      Module.Oriented.positiveOrientation.oangle (Y -ᵥ Z) (X -ᵥ Z) := rfl
  have e3 : EuclideanGeometry.oangle Z X Y =
      Module.Oriented.positiveOrientation.oangle (Z -ᵥ X) (Y -ᵥ X) := rfl
  rw [e1, e2, e3, ← neg_vsub_eq_vsub_rev Y Z, ← neg_vsub_eq_vsub_rev Z X,
    ← neg_vsub_eq_vsub_rev X Y, Orientation.two_zsmul_oangle_neg_right _ _ _,
    Orientation.two_zsmul_oangle_neg_right _ _ _, Orientation.two_zsmul_oangle_neg_right _ _ _]
  have hadd : Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Y -ᵥ Z) +
        Module.Oriented.positiveOrientation.oangle (Y -ᵥ Z) (Z -ᵥ X) =
      Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Z -ᵥ X) :=
    Orientation.oangle_add _ hp hq hr
  have hadd2 : Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Z -ᵥ X) +
        Module.Oriented.positiveOrientation.oangle (Z -ᵥ X) (X -ᵥ Y) =
      Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (X -ᵥ Y) :=
    Orientation.oangle_add _ hp hr hp
  have hself : Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (X -ᵥ Y) = 0 :=
    Orientation.oangle_self _ _
  calc (2 : ℤ) • Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Y -ᵥ Z) +
          (2 : ℤ) • Module.Oriented.positiveOrientation.oangle (Y -ᵥ Z) (Z -ᵥ X) +
        (2 : ℤ) • Module.Oriented.positiveOrientation.oangle (Z -ᵥ X) (X -ᵥ Y)
        = (2 : ℤ) • (Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Y -ᵥ Z) +
            Module.Oriented.positiveOrientation.oangle (Y -ᵥ Z) (Z -ᵥ X) +
          Module.Oriented.positiveOrientation.oangle (Z -ᵥ X) (X -ᵥ Y)) := by
        simp only [smul_add]
      _ = (2 : ℤ) • (Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (Z -ᵥ X) +
          Module.Oriented.positiveOrientation.oangle (Z -ᵥ X) (X -ᵥ Y)) := by
        rw [hadd]
      _ = (2 : ℤ) • Module.Oriented.positiveOrientation.oangle (X -ᵥ Y) (X -ᵥ Y) := by
        rw [hadd2]
      _ = 0 := by rw [hself, smul_zero]

private theorem miquel_aux_line_angle {A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (h1 : affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({A', B'} : Set (EuclideanSpace ℝ (Fin 2))))
    (h2 : affineSpan ℝ ({C, B} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({C', B'} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (2 : ℤ) • EuclideanGeometry.oangle A B C =
      (2 : ℤ) • EuclideanGeometry.oangle A' B' C' := by
  refine EuclideanGeometry.two_zsmul_oangle_of_parallel ?_ ?_
  · rw [h1]; exact AffineSubspace.Parallel.refl _
  · rw [h2]; exact AffineSubspace.Parallel.refl _

private theorem miquel_aux_exterior_angle {X Y Z : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X) :
    (2 : ℤ) • EuclideanGeometry.oangle X Y Z + (2 : ℤ) • EuclideanGeometry.oangle Y Z X =
      (2 : ℤ) • EuclideanGeometry.oangle Y X Z := by
  rw [EuclideanGeometry.oangle_rev Z X Y, smul_neg]
  exact eq_neg_iff_add_eq_zero.mpr (miquel_aux_trisum hXY hYZ hZX)

private theorem miquel_aux_tangent {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {F d : EuclideanSpace ℝ (Fin 2)} (hF : F ∈ s) (h : s.secondInter F d = F) :
    s.IsTangentAt F (affineSpan ℝ ({F, d +ᵥ F} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨hF, left_mem_affineSpan_pair _ _ _, affineSpan_le.mpr ?_⟩
  refine Set.insert_subset_iff.mpr ⟨s.self_mem_orthRadius F, Set.singleton_subset_iff.mpr ?_⟩
  rw [SetLike.mem_coe, EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vadd_vsub]
  exact EuclideanGeometry.Sphere.secondInter_eq_self_iff.mp h

private theorem miquel_aux_mem_circle {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {C D E X : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({C, D, E} : Set (EuclideanSpace ℝ (Fin 2))))
    (hC : C ∈ s) (hD : D ∈ s) (hE : E ∈ s)
    (h : (2 : ℤ) • EuclideanGeometry.oangle D X E = (2 : ℤ) • EuclideanGeometry.oangle D C E) :
    X ∈ s := by
  have hcos := EuclideanGeometry.cospherical_of_two_zsmul_oangle_eq_of_not_collinear h.symm
    (by rwa [Set.insert_comm D C])
  obtain ⟨t, ht⟩ := EuclideanGeometry.cospherical_iff_exists_sphere.mp hcos
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff,
    EuclideanGeometry.Sphere.mem_coe] at ht
  obtain ⟨hDt, hCt, hXt, hEt⟩ := ht
  have hts : t = s := by
    by_contra hne
    have he := EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      Fact.out hne (ne₁₂_of_not_collinear hnc) hCt hDt hEt hC hD hE
    exact he.elim (ne₁₃_of_not_collinear hnc).symm (ne₂₃_of_not_collinear hnc).symm
  exact hts ▸ hXt

/-- **Miquel's theorem.** Let $A$, $B$, $C$ be non-collinear points of the Euclidean plane
$\mathbb{R}^2$, and let $D$, $E$, $F$ be points on the lines $BC$, $CA$, $AB$ respectively with
$D \ne B$, $D \ne C$, $E \ne C$, $E \ne A$, $F \ne A$ and $F \ne B$. If $A$, $E$, $F$ lie on the
circle with center $O_1$ and radius $r_1$, $B$, $F$, $D$ lie on the circle with center $O_2$ and
radius $r_2$, and $C$, $D$, $E$ lie on the circle with center $O_3$ and radius $r_3$, then these
three circles have a common point.

Source: https://en.wikipedia.org/wiki/Miquel%27s_theorem (statement miquel-theorem-s1).
Proves `Wanted` entry `miquel_theorem`.
-/
theorem miquel_theorem (A B C D E F : EuclideanSpace ℝ (Fin 2))
    (hTri : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hD : D ∈ affineSpan ℝ ({B, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hE : E ∈ affineSpan ℝ ({C, A} : Set (EuclideanSpace ℝ (Fin 2))))
    (hF : F ∈ affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))))
    (hDB : D ≠ B) (hDC : D ≠ C)
    (hEC : E ≠ C) (hEA : E ≠ A)
    (hFA : F ≠ A) (hFB : F ≠ B)
    (O1 O2 O3 : EuclideanSpace ℝ (Fin 2)) (r1 r2 r3 : ℝ)
    (hAEF : A ∈ Metric.sphere O1 r1 ∧ E ∈ Metric.sphere O1 r1 ∧ F ∈ Metric.sphere O1 r1)
    (hBFD : B ∈ Metric.sphere O2 r2 ∧ F ∈ Metric.sphere O2 r2 ∧ D ∈ Metric.sphere O2 r2)
    (hCDE : C ∈ Metric.sphere O3 r3 ∧ D ∈ Metric.sphere O3 r3 ∧ E ∈ Metric.sphere O3 r3) :
    ∃ M, M ∈ Metric.sphere O1 r1 ∧ M ∈ Metric.sphere O2 r2 ∧ M ∈ Metric.sphere O3 r3 := by
  have hAB : A ≠ B := ne₁₂_of_not_collinear hTri
  have hAC : A ≠ C := ne₁₃_of_not_collinear hTri
  have hBC : B ≠ C := ne₂₃_of_not_collinear hTri
  have eCAB : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {C, A, B} := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have eBCA : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {B, C, A} := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hCAB : ¬ Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := eCAB ▸ hTri
  have hBCA : ¬ Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) := eBCA ▸ hTri
  have hncCDE : ¬ Collinear ℝ ({C, D, E} : Set (EuclideanSpace ℝ (Fin 2))) :=
    miquel_aux_noncoll hTri hD hE hDC hEC
  have hncAEF : ¬ Collinear ℝ ({A, E, F} : Set (EuclideanSpace ℝ (Fin 2))) :=
    miquel_aux_noncoll hBCA hE hF hEA hFA
  have hncBFD : ¬ Collinear ℝ ({B, F, D} : Set (EuclideanSpace ℝ (Fin 2))) :=
    miquel_aux_noncoll hCAB hF hD hFB hDB
  have hDF : D ≠ F := (ne₂₃_of_not_collinear hncBFD).symm
  have hEF : E ≠ F := ne₂₃_of_not_collinear hncAEF
  have hA1 : A ∈ (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hAEF.1
  have hE1 : E ∈ (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hAEF.2.1
  have hF1 : F ∈ (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hAEF.2.2
  have hB2 : B ∈ (⟨O2, r2⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hBFD.1
  have hF2 : F ∈ (⟨O2, r2⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hBFD.2.1
  have hD2 : D ∈ (⟨O2, r2⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hBFD.2.2
  have hC3 : C ∈ (⟨O3, r3⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hCDE.1
  have hD3 : D ∈ (⟨O3, r3⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hCDE.2.1
  have hE3 : E ∈ (⟨O3, r3⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hCDE.2.2
  -- line identities used in both cases
  have hDCB : D ∈ affineSpan ℝ ({C, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    miquel_aux_swap_mem hD
  have L1 : affineSpan ℝ ({D, B} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({C, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_left_mem_of_ne hDCB hDB
  have Laii : affineSpan ℝ ({F, B} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_left_mem_of_ne hF hFB
  have Lbi : affineSpan ℝ ({F, A} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({B, A} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_left_mem_of_ne (miquel_aux_swap_mem hF) hFA
  have L4 : affineSpan ℝ ({A, E} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_right_mem_of_ne (miquel_aux_swap_mem hE) hEA
  have L4' : affineSpan ℝ ({E, A} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({C, A} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (miquel_aux_span_symm E A).trans (L4.trans (miquel_aux_span_symm A C))
  have L5 : affineSpan ℝ ({D, C} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_left_mem_of_ne hD hDC
  have L6 : affineSpan ℝ ({E, C} : Set (EuclideanSpace ℝ (Fin 2))) =
      affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_left_mem_of_ne (miquel_aux_swap_mem hE) hEC
  have hSum : (2 : ℤ) • EuclideanGeometry.oangle D B F + (2 : ℤ) • EuclideanGeometry.oangle F A E =
      (2 : ℤ) • EuclideanGeometry.oangle D C E := by
    rw [miquel_aux_line_angle L1 Laii, miquel_aux_line_angle Lbi L4', miquel_aux_line_angle L5 L6]
    exact miquel_aux_exterior_angle hBC.symm hAB.symm hAC
  by_cases hO : O1 = O2
  · have hr : r1 = r2 := by
      have e1 : dist F O1 = r1 := Metric.mem_sphere.mp hAEF.2.2
      have e2 : dist F O2 = r2 := Metric.mem_sphere.mp hBFD.2.1
      rw [hO] at e1
      exact e1.symm.trans e2
    have hss : (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) =
        ⟨O2, r2⟩ := by
      rw [hO, hr]
    have hDs1 : D ∈ (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
      rw [hss]
      exact hD2
    exact ⟨D, hDs1, hBFD.2.2, hCDE.2.1⟩
  · have hO12 : O1 ≠ O2 := hO
    have hw : O1 -ᵥ O2 ≠ 0 := vsub_ne_zero.mpr hO12
    set d : EuclideanSpace ℝ (Fin 2) :=
      Orientation.rotation Module.Oriented.positiveOrientation (Real.pi / 2 : ℝ)
        (O1 -ᵥ O2) with hddef
    have hdw : inner ℝ (O1 -ᵥ O2) d = 0 :=
      Orientation.inner_rotation_pi_div_two_right _ _
    have hd_ne : d ≠ 0 := by
      intro h
      apply hw
      exact (Orientation.rotation Module.Oriented.positiveOrientation
        (Real.pi / 2 : ℝ)).injective (h.trans (map_zero _).symm)
    set M : EuclideanSpace ℝ (Fin 2) :=
      (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).secondInter
        F d with hMdef
    have hMs1 : M ∈ (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanGeometry.Sphere.secondInter_mem d).mpr hF1
    have hMM : M =
        (⟨O2, r2⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).secondInter
          F d := by
      have h := EuclideanGeometry.Sphere.secondInter_vsub_secondInter
        (⟨O1, r1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
        (⟨O2, r2⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) F d
      have h0 : inner ℝ d (O1 -ᵥ O2) = 0 := by
        rw [real_inner_comm]
        exact hdw
      rw [h0, mul_zero, zero_div, zero_smul] at h
      exact vsub_eq_zero_iff_eq.mp h
    have hMs2 : M ∈ (⟨O2, r2⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
      rw [hMM]
      exact (EuclideanGeometry.Sphere.secondInter_mem d).mpr hF2
    refine ⟨M, hMs1, hMs2, ?_⟩
    by_cases hMD : M = D
    · rw [hMD]
      exact hD3
    by_cases hME : M = E
    · rw [hME]
      exact hE3
    refine miquel_aux_mem_circle (X := M) (s := ⟨O3, r3⟩) hncCDE hC3 hD3 hE3 ?_
    rw [← hSum]
    by_cases hMF : M = F
    · -- Tangency: the common tangent gives equal angles at E and D.
      rw [hMF]
      set Q : EuclideanSpace ℝ (Fin 2) := d +ᵥ F with hQdef
      have hQv : Q -ᵥ F = d := vadd_vsub _ _
      have hQF : Q ≠ F := by
        intro h
        apply hd_ne
        rw [← hQv, h, vsub_self]
      have htan1 := miquel_aux_tangent (d := d) hF1 hMF
      have htan2 := miquel_aux_tangent hF2 (hMM.symm.trans hMF)
      have T1 := EuclideanGeometry.Sphere.two_zsmul_oangle_tangent_eq hF1 hA1 hE1 htan1 hQF hEF hEA
      have T2 := EuclideanGeometry.Sphere.two_zsmul_oangle_tangent_eq hF2 hB2 hD2 htan2 hQF hDF hDB
      have hFAFB : affineSpan ℝ ({A, F} : Set (EuclideanSpace ℝ (Fin 2))) =
          affineSpan ℝ ({B, F} : Set (EuclideanSpace ℝ (Fin 2))) :=
        (miquel_aux_span_symm A F).trans
          (Lbi.trans ((miquel_aux_span_symm B A).trans (Laii.symm.trans
            (miquel_aux_span_symm F B))))
      have hEqual : (2 : ℤ) • EuclideanGeometry.oangle F E A =
          (2 : ℤ) • EuclideanGeometry.oangle F D B :=
        T1.symm.trans ((miquel_aux_line_angle rfl hFAFB).trans T2)
      have hBFE : (2 : ℤ) • EuclideanGeometry.oangle B F E =
          (2 : ℤ) • EuclideanGeometry.oangle A F E := miquel_aux_line_angle hFAFB.symm rfl
      rw [← EuclideanGeometry.oangle_add hDF hFB.symm hEF, smul_add, hBFE,
        ← miquel_aux_exterior_angle hDF.symm hDB hFB.symm,
        ← miquel_aux_exterior_angle hFA hEA.symm hEF,
        ← hEqual, EuclideanGeometry.oangle_rev F E A, smul_neg]
      abel
    · -- Transverse intersection: use the inscribed angles on the two circles.
      rw [← EuclideanGeometry.oangle_add (Ne.symm hMD) (Ne.symm hMF) (Ne.symm hME), smul_add,
        EuclideanGeometry.Sphere.two_zsmul_oangle_eq hD2 hMs2 hB2 hF2 hMD hMF hDB.symm hFB.symm,
        EuclideanGeometry.Sphere.two_zsmul_oangle_eq hF1 hMs1 hA1 hE1 hMF hME hFA.symm hEA.symm]

end

end MetaMathlibExt
