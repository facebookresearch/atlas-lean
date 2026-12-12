/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RightVFiltrationModels

/-!
# The vanishing Euler composition for actual right V-operators

For a rational V-filtration of a right differential module and graded operators
normalized on original section lifts, `var` followed by `can` on `grV^(-1)` is the
right Euler operator at index `-1`. The Weyl relation rewrites `∂t - 1` as `t∂`;
right multiplication by `t∂` acts first by `t` and then by `∂`. The graded maps
therefore agree after precomposition with the epimorphic graded projection.

## References

* Morihiko Saito, *On the definition of mixed Hodge modules*, arXiv:1307.2140v5
  (2013), §§2.1 and 2.4(ii), https://arxiv.org/abs/1307.2140v5.
  The result uses Saito's right-module indexing and normalization of `can`;
  the identity is a consequence of those conventions and the Weyl relation.
* `MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualNearbyEulerComposition`,
  `actual_nearby_euler_composition`, for the section-lift and epi-cancellation argument.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition

open _root_.CategoryTheory _root_.Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RightDifferentialModules
open MathlibExt.AlgebraicGeometry.RightCoordinateDifferentials
open MathlibExt.AlgebraicGeometry.RightVFiltrationModels

variable (k : Type) [CommRing k] [Algebra ℚ k] (M : Type) [TopologicalSpace M]
  (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k)
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (C : CoordinateDerivation k M O) (N : RightModule k M O)
  (V : RationalVFiltration k M O C N)

/-- The actual Weyl relation identifies vanishing var-can with partial*t-1. -/
theorem actual_vanishing_euler_composition (A : GradedVOperators k M O C N V) :
    vanishingNilpotent k M O C N V A = A.eulerMap (-1) := by
  have hEuler (W : Opens M) (s : N.val.obj (op W)) :
      rightEuler k M O C N W (algebraMap ℚ k (-1)) s =
        rightPartial k M O C N W (rightCoordinate k M O C N W s) := by
    have hFinite : eulerFinite k M O C W (algebraMap ℚ k (-1)) =
        coordinateFinite k M O C W * partialFinite k M O C W := by
      simp only [eulerFinite, map_neg, map_one, ← sub_eq_add_neg]
      rw [← partial_coordinate_weyl k M O C W, sub_sub_cancel]
    unfold rightEuler rightCoordinate rightPartial
    rw [hFinite, rightAct_mul]
  let G := gradedV k M O C N V
  let π := gradedProjection k M O C N V
  -- Transport the normalization law, including its section lift, to the simplified index.
  have normalize {a b c : ℚ} (h : b = c) (f : G a ⟶ G b) (W : Opens M)
      (x : (G a).val.obj (op W)) (r : N.val.obj (op W))
      (t : (V.term c).toSheafOfModules.val.obj (op W))
      (hf : ∀ u : (V.term b).toSheafOfModules.val.obj (op W),
        ((V.term b).ι.val.app (op W)).hom u = r →
          (f.val.app (op W)).hom x = ((π b).val.app (op W)).hom u)
      (ht : ((V.term c).ι.val.app (op W)).hom t = r) :
      ((f ≫ eqToHom (congrArg G h)).val.app (op W)).hom x =
        ((π c).val.app (op W)).hom t := by
    subst c
    simpa using hf t ht
  have h₀ : (-1 : ℚ) + 1 = 0 := neg_add_cancel 1
  have h₁ : (0 : ℚ) - 1 = -1 := zero_sub 1
  have hvar : var k M O C N V A = A.coordinateMap (-1) ≫ eqToHom (congrArg G h₀) := by
    change cast (congrArg (fun W => G (-1) ⟶ W) (congrArg G h₀)) (A.coordinateMap (-1)) = _
    exact congrArg_cast_hom_right _ (congrArg G h₀).symm
  have hcan : can k M O C N V A = A.partialMap 0 ≫ eqToHom (congrArg G h₁) := by
    change cast (congrArg (fun W => G 0 ⟶ W) (congrArg G h₁)) (A.partialMap 0) = _
    exact congrArg_cast_hom_right _ (congrArg G h₁).symm
  have : Epi (π (-1)) := Limits.coequalizer.π_epi
  apply End.ext
  change var k M O C N V A ≫ can k M O C N V A = (A.eulerMap (-1)).asHom
  apply (cancel_epi (π (-1))).mp
  ext U s
  obtain ⟨W⟩ := U
  let x := ((V.term (-1)).ι.val.app (op W)).hom s
  let y := rightCoordinate k M O C N W x
  let z := rightPartial k M O C N W y
  let t : (V.term 0).toSheafOfModules.val.obj (op W) :=
    ⟨y, by simpa only [h₀] using V.coordinateAction (-1) W x s.property⟩
  let u : (V.term (-1)).toSheafOfModules.val.obj (op W) :=
    ⟨z, by simpa only [h₁] using V.partialAction 0 W y t.property⟩
  have ht : ((V.term 0).ι.val.app (op W)).hom t = y := rfl
  have hu : ((V.term (-1)).ι.val.app (op W)).hom u = z := rfl
  have hcoord := normalize h₀ (A.coordinateMap (-1)) W _ y t (A.coordinate_normal (-1) W s) ht
  have hpart := normalize h₁ (A.partialMap 0) W _ z u (A.partial_normal 0 W t) hu
  have he := A.euler_normal (-1) W s u (hu.trans (hEuler W x).symm)
  rw [hvar, hcan]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hcoord hpart ⊢
  rw [hcoord, hpart, he]

end MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualVanishingEulerComposition
