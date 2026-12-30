/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
public import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorSources

/-!
# Scalar extension at the identity in a Koszul evaluation

The unit of scalar extension is an isomorphism at the identity. Both
normalizations of a localized assembly have the same sum map, so they
conjugate the termwise comparison by the unit isomorphism.
-/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Category
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

open BoundedProjectiveDeterminants BoundedScalarDeterminants
open GlobalBoundedDeterminantModels DeterminantScalarTensorModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{0}}

private def unitor (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars (CommRingCat.Hom.hom (𝟙 R))).obj M ≅ M :=
  (ModuleCat.extendScalarsId R).app M

private theorem unitor_vector (M : ModuleCat.{0} R) (x : M) :
    (unitor M).hom (vector (𝟙 R) M x) = x :=
  (unitor M).toLinearEquiv.apply_symm_apply x

/-- The scalar extension unit at the identity of any commutative ring
is injective on every module, by `ModuleCat.extendScalarsId`. -/
theorem vector_id_injective (M : ModuleCat.{0} R) :
    Function.Injective (vector (𝟙 R) M) :=
  Function.LeftInverse.injective (unitor_vector M)

/-- Specialize `WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants.scalarTensorSources`
to the identity ring map. -/
abbrev identityTensorSources (R : CommRingCat.{0}) : ScalarTensorSources (𝟙 R) :=
  WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants.scalarTensorSources (𝟙 R)

-- The global determinant sources are defined for this fixed universe.
set_option linter.concreteInstances false

variable [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  (I : DeterminantSources) (C : Complex R)

/-- For fixed derived scalar extensions and determinant sources in universe zero,
the scalar presentation at the identity is isomorphic to the original bounded
finite projective complex. -/
def identityScalarIso : C.cochain ≅ (I.scalar (𝟙 R) C).target.cochain :=
  HomologicalComplex.Hom.isoOfComponents
    (C₂ := AffineDerivedCoefficientModules.scalarComplex (𝟙 R) C.cochain)
    (fun i ↦ (unitor (C.cochain.X i)).symm)
    (fun i j _ ↦ ((ModuleCat.extendScalarsId R).inv.naturality (C.cochain.d i j)).symm) ≪≫
      (I.scalar (𝟙 R) C).cochain.symm

private theorem scalar_apply (i : ℤ) (x : C.cochain.X i) :
    (identityScalarIso I C).hom.f i x =
      component (𝟙 R) C (I.scalar (𝟙 R) C) i x := rfl

variable {m : ℕ} {Q : Finset (Fin m) → Complex R}
  {M N : TotalTermModel R Q}
  (L : LocalizedAssembly I (𝟙 R) Q M.complex M.assembly)
  (L' : LocalizedAssembly I (𝟙 R) Q N.complex N.assembly)

private theorem assembly_square (i : ℤ) :
    (identityScalarIso I N.complex).hom.f i ≫ (L'.termIso i).hom ≫ (L.termIso i).inv =
      eqToHom ((N.terms i).trans (M.terms i).symm) ≫ (identityScalarIso I M.complex).hom.f i := by
  rw [← cancel_mono (L.termIso i).hom]
  simp only [assoc, Iso.inv_hom_id, comp_id]
  ext x
  simp only [ModuleCat.comp_apply, scalar_apply, L.normalized, L'.normalized]
  apply congrArg (sumScalarMap I (𝟙 R) Q i (subsets m))
  change (eqToHom (N.terms i)) x = eqToHom (M.terms i)
    (eqToHom ((N.terms i).trans (M.terms i).symm) x)
  rw [← ModuleCat.comp_apply, eqToHom_trans]

/-- For fixed derived scalar extensions and determinant sources in universe zero,
given normalized localizations of two literal total models over a commutative
ring at the identity, a cochain comparison of determinant one in every degree
retains determinant one in each pair of localized assembly coordinates. -/
theorem localized_det_one (e : M.complex.cochain ≅ N.complex.cochain)
    (h : ∀ i, LinearMap.det (e.hom.f i ≫ eqToHom ((N.terms i).trans (M.terms i).symm)).hom = 1)
    (i : ℤ) :
    LinearMap.det (((identityScalarIso I M.complex).symm ≪≫ e ≪≫
      identityScalarIso I N.complex).hom.f i ≫ (L'.termIso i).hom ≫ (L.termIso i).inv).hom = 1 := by
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f, assoc]
  rw [assembly_square]
  exact (LinearMap.det_conj (e.hom.f i ≫ eqToHom ((N.terms i).trans (M.terms i).symm)).hom
    (HomologicalComplex.Hom.isoApp (identityScalarIso I M.complex) i).toLinearEquiv).trans (h i)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
