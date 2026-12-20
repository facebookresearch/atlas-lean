/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Released under Apache 2.0 license.

The argument is adapted from AxiomMath/Stacks,
StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/Exactness.lean,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated

/-!
# Triangulated right derivation from K-injective resolutions

An exact functor out of the homotopy category has an exact right-derived
functor when K-injective resolutions exist. The proof represents each derived
morphism by a morphism between K-injective complexes and uses closure of the
K-injectives under distinguished triangles. Shift compatibility is the
canonical structure induced by the derived unit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

/-- K-injective resolutions earn triangulation of a right-derived functor,
with the shift compatibility constructed from its universal derived unit. -/
theorem isTriangulated_rightDerived_of_kInjective_resolutions
    {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q)
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (RF : DerivedCategory C ⥤ D) (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] :
    letI := Functor.IsRightDerivedFunctor.commShift RF α
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) ℤ
    RF.IsTriangulated := by
  letI := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) ℤ
  letI := F.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions hC
  have hα (I : CochainComplex C ℤ) (hI : I.IsKInjective) :
      IsIso (α.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) := by
    letI := hI
    exact F.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α I
  have reps (X : DerivedCategory C) : ∃ I : CochainComplex C ℤ,
      I.IsKInjective ∧
        Nonempty (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≅ X) := by
    obtain ⟨I, q, hI, hq⟩ := hC (DerivedCategory.Q.objPreimage X)
    letI := hq
    exact ⟨I, hI, ⟨(DerivedCategory.quotientCompQhIso C).app I ≪≫
      (asIso (DerivedCategory.Q.map q)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩
  refine Functor.isTriangulated_of_leftExtension RF α fun X Y f ↦ ?_
  obtain ⟨I, hI, ⟨eI⟩⟩ := reps X
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := reps Y
  letI := hI
  letI := hJ
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) J).surjective
      (eI.hom ≫ f ≫ eJ.inv)
  obtain ⟨Z, k, δ, hT⟩ := distinguished_cocone_triangle g
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  have hZ : CochainComplex.IsKInjective Z := by
    rw [CochainComplex.isKInjective_iff_rightOrthogonal]
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT
      (CochainComplex.IsKInjective.rightOrthogonal I)
      (CochainComplex.IsKInjective.rightOrthogonal J)
  refine ⟨Triangle.mk g k δ, hT, hα I hI, hα J hJ, hα Z hZ,
    ⟨Arrow.isoMk eI eJ ?_⟩⟩
  simp [hg]

end CategoryTheory.Functor
