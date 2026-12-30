/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteTransfersMotivicStandardSchemes

/-!
# Tests for the standard affine, torus and simplex schemes

A simplex coordinate vanishes on the face opposite to its vertex, the other coordinates restrict to
those of the face, and collapsing an edge adds its two coordinates. Inserting a unit in a torus
forgets one exponent. The origin of an affine space projects to the origin of its first factor, and
the affine space of dimension zero is its origin.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferProductModels
open MathlibExt.AlgebraicGeometry.MotivicStandardSchemes
open scoped Simplicial

namespace MathlibExtTest.AlgebraicGeometry.FiniteTransfersMotivicStandardSchemes

variable (k : Type) [Field k]

-- A coordinate vanishes on the face opposite to its vertex.
example (n : ℕ) (i : Fin (n + 2)) :
    (motivic_simplex_ring_maps k).map (SimplexCategory.δ i) (simplexVariable k (n + 1) i) = 0 :=
  ((motivic_simplex_ring_maps k).variable_eq (SimplexCategory.δ i) i).trans
    (Finset.sum_eq_zero fun j _ => ite_eq_right (i.succAbove_ne j))

-- The other coordinates restrict to those of the face.
example (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (motivic_simplex_ring_maps k).map (SimplexCategory.δ i)
      (simplexVariable k (n + 1) (i.succAbove j)) = simplexVariable k n j :=
  ((motivic_simplex_ring_maps k).variable_eq (SimplexCategory.δ i) (i.succAbove j)).trans
    ((Finset.sum_congr rfl fun _ _ => if_congr i.succAbove_right_inj rfl rfl).trans (by simp))

-- Collapsing an edge adds its two coordinates.
example : (motivic_simplex_ring_maps k).map (SimplexCategory.σ (n := 0) 0)
    (simplexVariable k 0 0) = simplexVariable k 1 0 + simplexVariable k 1 1 := by
  rw [SimplexRingMaps.variable_eq (n := ⦋0⦌)]
  exact Fin.sum_univ_two _

-- Setting one of two invertible coordinates to one forgets its exponent.
example (a b : ℤ) (c : k) :
    (motivic_torus_unit_ring_maps k).insert 1 0 (.single ![a, b] c) = .single ![b] c :=
  (TorusRingMaps.monomial_eq _ 1 0 _ _).trans (congrArg (AddMonoidAlgebra.single · c)
    (funext fun i => by fin_cases i; rfl))

example (a b : ℤ) (c : k) :
    (motivic_torus_unit_ring_maps k).insert 1 1 (.single ![a, b] c) = .single ![a] c :=
  (TorusRingMaps.monomial_eq _ 1 1 _ _).trans (congrArg (AddMonoidAlgebra.single · c)
    (funext fun i => by fin_cases i; rfl))

variable {k} {P : SmoothProductSystem k}

private theorem zero_left (A : StandardSchemes P) (n : ℕ) :
    (A.zero n).left = P.unitIso.hom ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (RingHom.id k) fun _ : Fin n => 0)) ≫ (A.affineIso n).inv := by
  rw [← A.zero_eq]
  simp

-- The origin of an affine space projects to the origin of its first factor.
example (q r : ℕ) :
    let A := motivic_standard_schemes k P
    A.zero (q + r) ≫ A.firstProjection q r = A.zero q := by
  intro A
  have h : (A.firstProjection q r).left = (A.affineIso (q + r)).hom ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename (Fin.castAdd r)).toRingHom) ≫ (A.affineIso q).inv := by
    rw [← A.firstProjection_eq]
    simp
  apply Over.OverMorphism.ext
  refine (congrArg₂ (· ≫ ·) (zero_left A (q + r)) h).trans ?_
  simp only [zero_left, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc]
  congr 3
  ext <;> simp

-- The affine space of dimension zero is its origin, so the complement is empty.
example : IsEmpty ((motivic_standard_schemes k P).complement 0).scheme.left := by
  let A := motivic_standard_schemes k P
  let f : affineRing k 0 →+* k := MvPolynomial.eval₂Hom (RingHom.id k) fun _ => 0
  have : IsIso (CommRingCat.ofHom f) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨fun a b h => by
      rw [a.eq_C_of_isEmpty, b.eq_C_of_isEmpty]
      simpa [f, MvPolynomial.constantCoeff_eq] using h, fun a => ⟨.C a, by simp [f]⟩⟩
  have : IsIso (A.zero 0).left := by
    rw [zero_left]
    infer_instance
  have h := A.complement_eq 0
  rwa [Set.range_eq_univ.mpr (A.zero 0).left.surjective, Set.compl_univ,
    Set.range_eq_empty_iff] at h

end MathlibExtTest.AlgebraicGeometry.FiniteTransfersMotivicStandardSchemes
