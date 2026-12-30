/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

/-!
# Points of the general linear group scheme

The determinant-localized scheme over a commutative ring `B` represents invertible matrices
of global sections on `B`-schemes. On affine tests the entries are the images of the localized
matrix coordinates, including for the zero algebra and in rank zero.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

variable (B : Type) [CommRing B] (n : ℕ)

private def universalUnit : GL (Fin n) (CoordinateRing B n) :=
  Matrix.GeneralLinearGroup.mk''
    ((algebraMap _ (CoordinateRing B n)).mapMatrix (universalMatrix B n)) (by
      rw [← RingHom.map_det]
      exact IsLocalization.Away.algebraMap_isUnit _)

variable {A : Type} [CommRing A] [Algebra B A]

private def evaluate (g : GL (Fin n) A) : CoordinateRing B n →ₐ[B] A :=
  let f : MvPolynomial (Fin n × Fin n) B →ₐ[B] A := MvPolynomial.aeval fun ij ↦ g ij.1 ij.2
  IsLocalization.Away.liftAlgHom (universalMatrix B n).det (f := f) (by
    have h : f.mapMatrix (universalMatrix B n) = g.val := by
      ext i j
      exact MvPolynomial.aeval_X _ _
    rw [AlgHom.map_det, h]
    exact Matrix.isUnits_det_units g)

private lemma evaluate_entry (g : GL (Fin n) A) (i j : Fin n) :
    evaluate B n g (universalUnit B n i j) = g i j := by
  change evaluate B n g (algebraMap (MvPolynomial (Fin n × Fin n) B) (CoordinateRing B n)
    (MvPolynomial.X (i, j))) = _
  simp only [evaluate, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_X _ _

private def matrixEquiv : (CoordinateRing B n →ₐ[B] A) ≃ GL (Fin n) A where
  toFun f := Matrix.GeneralLinearGroup.map f.toRingHom (universalUnit B n)
  invFun := evaluate B n
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (universalMatrix B n).det)
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    exact evaluate_entry B n _ i j
  right_inv g := Matrix.GeneralLinearGroup.ext (evaluate_entry B n g)

private def affineHomEquiv (X : Over (Spec (.of B))) (R : Type) [CommRing R] [Algebra B R] :
    letI := ((Scheme.ΓSpecIso (.of B)).inv ≫ X.hom.appTop).hom.toAlgebra
    (X ⟶ Over.mk (Spec.algebraMap B R)) ≃ (R →ₐ[B] Γ(X.left, ⊤)) := by
  letI := ((Scheme.ΓSpecIso (.of B)).inv ≫ X.hom.appTop).hom.toAlgebra
  let e : (X.left ⟶ Spec (.of R)) ≃ (CommRingCat.of R ⟶ Γ(X.left, ⊤)) :=
    (Quiver.Hom.opEquiv.trans (ΓSpec.adjunction.homEquiv X.left (op (.of R)))).symm
  let over : (X ⟶ Over.mk (Spec.algebraMap B R)) ≃
      {f : X.left ⟶ Spec (.of R) // f ≫ Spec.algebraMap B R = X.hom} :=
    ⟨fun f ↦ ⟨f.left, f.w⟩, fun f ↦ Over.homMk f.1 f.2, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine over.trans ((e.subtypeEquiv ?_).trans
    ((CommAlgCat.homEquivCommRingCat (.of B R) (.of B Γ(X.left, ⊤))).symm.trans
      (ConcreteCategory.homEquiv.trans (.refl _))))
  intro f
  change f ≫ Spec.map (CommRingCat.ofHom (algebraMap B R)) = X.hom ↔
    (CommRingCat.ofHom (algebraMap B R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
      ((Scheme.ΓSpecIso (.of B)).inv ≫ X.hom.appTop).hom
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    ← Scheme.Hom.comp_appTop]
  exact ⟨fun h ↦ by rw [h], fun h ↦ ext_to_Spec (CommRingCat.hom_ext h)⟩

private def matrixGroups : CommRingCat.{0} ⥤ GrpCat.{0} where
  obj R := GrpCat.of (GL (Fin n) R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

private def globalGroups : (Over (Spec (.of B)))ᵒᵖ ⥤ GrpCat.{0} :=
  (Over.forget _).op ⋙ Scheme.Γ ⋙ matrixGroups n

private def represented : (globalGroups B n ⋙ forget GrpCat).RepresentableBy (scheme B n) where
  homEquiv {X} :=
    letI := ((Scheme.ΓSpecIso (.of B)).inv ≫ X.hom.appTop).hom.toAlgebra
    (affineHomEquiv B X (CoordinateRing B n)).trans (matrixEquiv B n)
  homEquiv_comp {X Y} f g := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (f.left ≫ g.left).appTop.hom _ = f.left.appTop.hom (g.left.appTop.hom _)
    rw [Scheme.Hom.comp_appTop]
    rfl

private def affineGroupsIso : (testSchemes B).rightOp ⋙ globalGroups B n ≅ linearGroups B n :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (forget₂ (CommAlgCat B) CommRingCat) Scheme.SpecΓIdentity)
    (matrixGroups n)

private lemma sections_eq_preimage {R S : CommRingCat} (f : Spec S ⟶ Spec R) :
    (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso S).hom = Spec.preimage f := by
  rw [← Spec.map_preimage f, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Spec.preimage_map]

/-- Realize the fixed determinant-localized coordinate scheme on every algebra. -/
public def generalLinearPointRealization (B : Type) [CommRing B] (n : ℕ) :
    PointRealization B n where
  group := GrpObj.ofRepresentableBy _ _ (represented B n)
  points := Functor.isoWhiskerLeft (testSchemes B).rightOp
      (yonedaGrpObjIsoOfRepresentableBy _ _ (represented B n)) ≪≫ affineGroupsIso B n
  coordinates _ g i j :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (sections_eq_preimage g.left))
      (universalUnit B n i j)

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
