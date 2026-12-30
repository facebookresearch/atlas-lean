/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleModel
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# The singleton reader and its projective augmentation

The cohomology of left derivation of the singleton in integer degree `-p`
is compared with the ordinary `p`th left-derived functor through the same
projective resolution. At degree zero the comparison recovers the native
map `L₀F(X) → F(X)` and its original augmentation formula. Preservation of
finite colimits is required only for its identification with `F(X)`.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- Coefficient application and extension by zero identify the two degree conventions. -/
def coefficientExtendHomologyIso (p : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homology (-(p : ℤ)) ≅
      ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).homology p :=
  ((HomologicalComplex.homologyFunctor D (.up ℤ) (-(p : ℤ))).mapIso
    ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).app P.complex)).symm ≪≫
      ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).extendHomologyIso
        ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f p = -(p : ℤ))

/-- The original augmentation read through opcycles and extension by zero. -/
def actualSingleCounitReadout :
    ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homology 0 ⟶ F.obj X :=
  (P.coefficientExtendHomologyIso F 0).hom ≫
    (ChainComplex.isoHomologyι₀ ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)).hom ≫
      P.fromLeftDerivedZero' F

/-- The readout retains the original coefficient map of the augmentation. -/
@[reassoc]
theorem actualSingleCounitReadout_augmentation :
    ((F.mapHomologicalComplex (.down ℕ)).obj P.complex).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)).inv ≫
        (P.coefficientExtendHomologyIso F 0).inv ≫ P.actualSingleCounitReadout F =
      F.map (P.π.f 0) := by
  simp only [actualSingleCounitReadout, Iso.inv_hom_id_assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
  exact Eq.refl (F.map (P.π.f (0 : ℕ)))

variable [EnoughProjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- The bounded-derived singleton and ordinary left derivation are computed by the same
resolution. -/
def minusSingleReaderIso (p : ℕ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D (-(p : ℤ))).obj
        (F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ≅
      (F.leftDerived p).obj X :=
  P.minusSingleModelCohomologyIso F (-(p : ℤ)) ≪≫
    P.coefficientExtendHomologyIso F p ≪≫ (P.isoLeftDerivedObj F p).symm

/-- The ordinary computing isomorphism recovers extension homology of the mapped resolution. -/
@[reassoc]
theorem minusSingleReaderIso_resolution_readout (p : ℕ) :
    (P.minusSingleReaderIso F p).hom ≫ (P.isoLeftDerivedObj F p).hom =
      (P.minusSingleModelCohomologyIso F (-(p : ℤ))).hom ≫
        (P.coefficientExtendHomologyIso F p).hom := by
  simp only [minusSingleReaderIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The bounded-derived reader followed by `L₀F → F` is the actual augmentation readout. -/
@[reassoc]
theorem minusSingleReaderIso_nativeCounit :
    (P.minusSingleReaderIso F 0).hom ≫ F.fromLeftDerivedZero.app X =
      (P.minusSingleModelCohomologyIso F 0).hom ≫ P.actualSingleCounitReadout F := by
  rw [P.fromLeftDerivedZero_eq F]
  have h₀ :
      (P.minusSingleReaderIso F 0).hom ≫ (P.isoLeftDerivedObj F 0).hom =
        (P.minusSingleModelCohomologyIso F (0 : ℤ)).hom ≫
          (P.coefficientExtendHomologyIso F 0).hom := by
    exact P.minusSingleReaderIso_resolution_readout F (0 : ℕ)
  simpa only [actualSingleCounitReadout, Category.assoc] using
    congrArg (fun a => a ≫
      (ChainComplex.isoHomologyι₀ ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)).hom ≫
        P.fromLeftDerivedZero' F) h₀

/-- For a right-exact coefficient functor, the computed singleton's degree-zero cohomology is
`F(X)`. -/
def minusSingleZeroIsoSelf [PreservesFiniteColimits F] :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D 0).obj
        (F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ≅
      F.obj X :=
  P.minusSingleReaderIso F 0 ≪≫ F.leftDerivedZeroIsoSelf.app X

/-- The self comparison is normalized by the original projective augmentation. -/
theorem minusSingleZeroIsoSelf_hom [PreservesFiniteColimits F] :
    (P.minusSingleZeroIsoSelf F).hom =
      (P.minusSingleModelCohomologyIso F 0).hom ≫ P.actualSingleCounitReadout F := by
  change (P.minusSingleReaderIso F 0).hom ≫ F.fromLeftDerivedZero.app X = _
  exact P.minusSingleReaderIso_nativeCounit F

end CategoryTheory.ProjectiveResolution
