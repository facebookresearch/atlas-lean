/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Bounded-below and total derived sections on essentially small sites

Let `J` be a Grothendieck topology on `C`, and let `A` be a Grothendieck
abelian coefficient category. We require `C` to be essentially small relative
to the morphism universe of `A`, and sheafification on its native small model.
Equivalence transports sheafification to `J`. Grothendieck completeness earns
the limits needed by that transport and by the native global-sections functor.
The native sheaf theorem then makes `Sheaf J A` Grothendieck abelian, giving
enough injectives and K-injective resolutions of every integer-indexed complex.

The original `Sheaf.Γ J A`, right adjoint to the constant-sheaf functor, is
additive. The existing bounded-to-total comparison therefore applies to the
whole bounded-below derived category. Its unit is the actual termwise sections
unit in localization coordinates. The coefficient and site object/morphism
universes, and both derived-category size interfaces, remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SmallSiteDerivedSections

universe uC vC uA vA wS wA

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
variable (A : Type uA) [Category.{vA} A] [Abelian A]
variable [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
variable [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]

/-- Native equivalence of sites transports actual small-model sheafification to `J`. -/
instance (priority := 100) hasSheafify : HasSheafify J A :=
  hasSheafifyEssentiallySmallSite J A

/-- Sheaves are Grothendieck abelian; the structured-arrow limits are earned from completeness. -/
instance sheaves_isGrothendieck : IsGrothendieckAbelian.{vA} (Sheaf J A) := by
  letI : ∀ (X : Cᵒᵖ),
      HasLimitsOfShape (StructuredArrow X (equivSmallModel.{vA} C).inverse.op) A :=
    fun X => hasLimitsOfShape_of_essentiallySmall _ A
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall J A

/-- The limits of underlying presheaves give the native constant-sheaf right adjoint. -/
instance (priority := 100) hasGlobalSections : HasGlobalSectionsFunctor J A := by
  letI : HasLimitsOfShape Cᵒᵖ A := hasLimitsOfShape_of_essentiallySmall Cᵒᵖ A
  infer_instance

/-- Global sections are the original native right adjoint of the constant-sheaf functor. -/
abbrev globalSections : Sheaf J A ⥤ A := Sheaf.Γ J A

instance globalSections_additive : (globalSections J A).Additive :=
  (constantSheafΓAdj J A).right_adjoint_additive

instance globalSections_preservesFiniteLimits : PreservesFiniteLimits (globalSections J A) := by
  infer_instance

/-- K-injective resolutions exist for every complex of the original sheaf category. -/
theorem exists_quasiIso_isKInjective (K : CochainComplex (Sheaf J A) ℤ) :
    ∃ (I : CochainComplex (Sheaf J A) ℤ) (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q :=
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (Sheaf J A) K

variable [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- Bounded-below derived sections of complexes of sheaves on `J`. -/
abbrev derivedSectionsPlus : DerivedCategory.Plus (Sheaf J A) ⥤ DerivedCategory.Plus A :=
  (globalSections J A).rightDerivedFunctorPlus

/-- Total derived sections use the actual universal right-derived functor. -/
abbrev totalDerivedSections : DerivedCategory (Sheaf J A) ⥤ DerivedCategory A :=
  ((globalSections J A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Sheaf J A) (ComplexShape.up ℤ))

/-- The existing comparison applies to the whole bounded-below derived category of sheaves. -/
def derivedSectionsPlusTotalIso :
    derivedSectionsPlus J A ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ totalDerivedSections J A :=
  (globalSections J A).rightDerivedFunctorPlusTotalIso

/-- The original termwise sections unit into total derived sections. -/
def termwiseToTotal :
    ((globalSections J A).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
        DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ totalDerivedSections J A) :=
  (globalSections J A).rightDerivedFunctorPlusToUnbounded
    (exists_quasiIso_isKInjective J A) (totalDerivedSections J A)
    (((globalSections J A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf J A) (ComplexShape.up ℤ)))

/-- The comparison retains the actual bounded-below cochain unit. -/
theorem termwiseToTotal_app (K : CochainComplex.Plus (Sheaf J A)) :
    (termwiseToTotal J A).app K =
      (DerivedCategory.Plus.ι (C := A)).map
          ((globalSections J A).rightDerivedFunctorPlusUnit.app K) ≫
        (derivedSectionsPlusTotalIso J A).hom.app (DerivedCategory.Plus.Q.obj K) :=
  (globalSections J A).rightDerivedFunctorPlusToUnbounded_app _ _ _ K

/-- Maps of the original bounded-below complexes commute with the termwise unit. -/
@[reassoc]
theorem termwiseToTotal_naturality {K L : CochainComplex.Plus (Sheaf J A)} (f : K ⟶ L) :
    (((globalSections J A).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
        DerivedCategory.Plus.ι).map f ≫ (termwiseToTotal J A).app L =
      (termwiseToTotal J A).app K ≫
        (DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ totalDerivedSections J A)).map f :=
  (termwiseToTotal J A).naturality f

/-- In localization coordinates this is the same actual total-derived unit. -/
theorem termwiseToTotal_cochain_unit (K : CochainComplex.Plus (Sheaf J A)) :
    (termwiseToTotal J A).app K =
      (DerivedCategory.quotientCompQhIso A).inv.app
          (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
        DerivedCategory.Qh.map
          (((globalSections J A).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K.obj) ≫
        (((globalSections J A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Sheaf J A) (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K.obj) ≫
        (totalDerivedSections J A).map
          ((DerivedCategory.quotientCompQhIso (Sheaf J A)).hom.app K.obj) :=
  (globalSections J A).rightDerivedFunctorPlusToUnbounded_cochain_unit _ _ _ K

/-- Bounded-below hypercohomology of sheaves in any integer degree. -/
abbrev hypercohomologyPlus (n : ℤ) : DerivedCategory.Plus (Sheaf J A) ⥤ A :=
  derivedSectionsPlus J A ⋙ DerivedCategory.Plus.homologyFunctor A n

/-- The same cohomology read from the actual total right-derived functor. -/
abbrev hypercohomologyTotal (n : ℤ) : DerivedCategory.Plus (Sheaf J A) ⥤ A :=
  DerivedCategory.Plus.ι ⋙ totalDerivedSections J A ⋙ DerivedCategory.homologyFunctor A n

/-- The whole-complex cohomology readers are canonically naturally isomorphic. -/
def hypercohomologyComparison (n : ℤ) :
    hypercohomologyPlus J A n ≅ hypercohomologyTotal J A n :=
  (globalSections J A).rightDerivedFunctorPlusUnboundedHomologyIso
    (exists_quasiIso_isKInjective J A) (totalDerivedSections J A)
    (((globalSections J A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf J A) (ComplexShape.up ℤ))) n

/-- The same comparison commutes with maps in the bounded-below derived category. -/
@[reassoc]
theorem hypercohomologyComparison_naturality (n : ℤ)
    {K L : DerivedCategory.Plus (Sheaf J A)} (f : K ⟶ L) :
    (hypercohomologyPlus J A n).map f ≫ (hypercohomologyComparison J A n).hom.app L =
      (hypercohomologyComparison J A n).hom.app K ≫ (hypercohomologyTotal J A n).map f :=
  (hypercohomologyComparison J A n).hom.naturality f

/-- The original termwise sections cohomology maps into total hypercohomology. -/
def termwiseCohomologyUnit (K : CochainComplex.Plus (Sheaf J A)) (n : ℤ) :
    (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).homology n ⟶
      (hypercohomologyTotal J A n).obj (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.homologyFunctorFactors A n).inv.app _ ≫
    (DerivedCategory.homologyFunctor A n).map ((termwiseToTotal J A).app K)

/-- Original cochain maps preserve the termwise cohomology-unit readout. -/
@[reassoc]
theorem termwiseCohomologyUnit_naturality {K L : CochainComplex.Plus (Sheaf J A)}
    (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
        (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n ≫
      termwiseCohomologyUnit J A L n = termwiseCohomologyUnit J A K n ≫
        (hypercohomologyTotal J A n).map (DerivedCategory.Plus.Q.map f) := by
  let H := DerivedCategory.homologyFunctor A n
  let φ (M : CochainComplex.Plus (Sheaf J A)) :=
    (DerivedCategory.homologyFunctorFactors A n).inv.app
      (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M.obj)
  have hφ := (DerivedCategory.homologyFunctorFactors A n).inv.naturality
    (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
  change HomologicalComplex.homologyMap
      (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n ≫ φ L =
    φ K ≫ H.map (DerivedCategory.Q.map
      (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)) at hφ
  have hu := congrArg (fun g => H.map g) ((termwiseToTotal J A).naturality f)
  simp only [Functor.map_comp] at hu
  change H.map (DerivedCategory.Q.map
      (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)) ≫
      H.map ((termwiseToTotal J A).app L) = H.map ((termwiseToTotal J A).app K) ≫
        (hypercohomologyTotal J A n).map (DerivedCategory.Plus.Q.map f) at hu
  change HomologicalComplex.homologyMap
      (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n ≫
      (φ L ≫ H.map ((termwiseToTotal J A).app L)) =
    (φ K ≫ H.map ((termwiseToTotal J A).app K)) ≫
      (hypercohomologyTotal J A n).map (DerivedCategory.Plus.Q.map f)
  rw [← Category.assoc, hφ, Category.assoc, hu, ← Category.assoc]

end CategoryTheory.SmallSiteDerivedSections
