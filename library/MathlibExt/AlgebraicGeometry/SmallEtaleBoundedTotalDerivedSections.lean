/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
This small-étale abelian-sheaf specialization uses the derived-sections conventions of
AxiomMath/Stacks, revision ea58435651f8d008abd1b5ec5e534e75a56957bb,
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleDerivedGlobalSectionsExistence.lean.
The referenced sources are licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Bounded-below and total derived sections on the small étale site

Let `X` be a scheme. Abelian sheaves on its small étale site form a
Grothendieck abelian category, so every cochain complex admits a quasi-isomorphism
to a K-injective complex. Global sections is the right adjoint
of the constant-sheaf functor and is additive.

The bounded-below functor `R⁺Γ` and the total right derived functor `RΓ` therefore
have the canonical comparison on the whole bounded-below derived category. It
retains the termwise global-sections unit and gives cohomology comparisons in every
integer degree. None of these definitions replace a complex by a single sheaf.

Coefficients lie in `AddCommGrpCat.{max (u + 1) v}`; this contains the universe of
objects of `X.Etale`. The sizes of the two derived categories remain independent.
No cohomological-dimension, product-exactness, or preservation-of-quasi-isomorphisms
hypothesis is imposed on global sections.

Restriction along a morphism of schemes requires the derived natural
transformation obtained from exact inverse image and the original sections unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe u v wS wA

namespace MathlibExt.AlgebraicGeometry

/-- The original category of abelian sheaves on the small étale site. -/
abbrev SmallEtaleAbSheaves (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

instance smallEtaleAb_hasSheafify (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} := by
  infer_instance

/-- Abelian sheaves on the small étale site form a Grothendieck category. -/
instance smallEtaleAb_isGrothendieck (X : Scheme.{u}) :
    IsGrothendieckAbelian.{max (u + 1) v} (SmallEtaleAbSheaves.{u, v} X) := by
  have : EssentiallySmall.{max (u + 1) v} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v}

/-- Global sections are right adjoint to the constant-sheaf functor. -/
abbrev smallEtaleGlobalSections (X : Scheme.{u}) :
    SmallEtaleAbSheaves.{u, v} X ⥤ AddCommGrpCat.{max (u + 1) v} :=
  Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}

instance smallEtaleGlobalSections_additive (X : Scheme.{u}) :
    (smallEtaleGlobalSections.{u, v} X).Additive :=
  (constantSheafΓAdj X.smallEtaleTopology
    AddCommGrpCat.{max (u + 1) v}).right_adjoint_additive

/-- K-injective resolutions exist for every complex of abelian étale sheaves. -/
theorem smallEtaleAb_exists_quasiIso_isKInjective (X : Scheme.{u})
    (K : CochainComplex (SmallEtaleAbSheaves.{u, v} X) ℤ) :
    ∃ (I : CochainComplex (SmallEtaleAbSheaves.{u, v} X) ℤ)
      (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q :=
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian K

variable (X : Scheme.{u})
variable [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
variable [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

/-- Bounded-below derived global sections of complexes of étale sheaves. -/
abbrev smallEtaleDerivedSectionsPlus :
    DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X) ⥤
      DerivedCategory.Plus AddCommGrpCat.{max (u + 1) v} :=
  (smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlus

/-- Total derived global sections, constructed by the universal right-derived functor. -/
abbrev smallEtaleTotalDerivedSections :
    DerivedCategory (SmallEtaleAbSheaves.{u, v} X) ⥤
      DerivedCategory AddCommGrpCat.{max (u + 1) v} :=
  ((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SmallEtaleAbSheaves.{u, v} X) (ComplexShape.up ℤ))

/-- The canonical whole-complex comparison of `R⁺Γ` and total `RΓ`. -/
def smallEtaleDerivedSectionsPlusTotalIso :
    smallEtaleDerivedSectionsPlus.{u, v, wS, wA} X ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X :=
  (smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusTotalIso

/-- The termwise sections unit into total derived sections on bounded-below cochains. -/
def smallEtaleTermwiseToTotal :
    ((smallEtaleGlobalSections.{u, v} X).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι ⟶
      DerivedCategory.Plus.Q ⋙
        (DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X) :=
  (smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusToUnbounded
    (smallEtaleAb_exists_quasiIso_isKInjective.{u, v} X)
    (smallEtaleTotalDerivedSections.{u, v, wS, wA} X)
    (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SmallEtaleAbSheaves.{u, v} X) (ComplexShape.up ℤ)))

/-- The comparison retains the original bounded-below cochain unit. -/
theorem smallEtaleTermwiseToTotal_app
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K =
      (DerivedCategory.Plus.ι (C := AddCommGrpCat.{max (u + 1) v})).map
          ((smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusUnit.app K) ≫
        (smallEtaleDerivedSectionsPlusTotalIso.{u, v, wS, wA} X).hom.app
          (DerivedCategory.Plus.Q.obj K) :=
  (smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusToUnbounded_app _ _ _ K

/-- Maps of bounded-below complexes commute with the termwise unit. -/
@[reassoc]
theorem smallEtaleTermwiseToTotal_naturality
    {K L : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (((smallEtaleGlobalSections.{u, v} X).mapCochainComplexPlus ⋙
        DerivedCategory.Plus.Q) ⋙ DerivedCategory.Plus.ι).map f ≫
        (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app L =
      (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K ≫
        (DerivedCategory.Plus.Q ⋙
          (DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X)).map f :=
  (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).naturality f

/-- The same termwise unit is the total-derived unit in localization coordinates. -/
theorem smallEtaleTermwiseToTotal_cochain_unit
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) :
    (smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K =
      (DerivedCategory.quotientCompQhIso AddCommGrpCat.{max (u + 1) v}).inv.app
          (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K.obj) ≫
        DerivedCategory.Qh.map
          (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).inv.app K.obj) ≫
        (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SmallEtaleAbSheaves.{u, v} X) (ComplexShape.up ℤ))).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K.obj) ≫
        (smallEtaleTotalDerivedSections.{u, v, wS, wA} X).map
          ((DerivedCategory.quotientCompQhIso (SmallEtaleAbSheaves.{u, v} X)).hom.app K.obj) :=
  (smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusToUnbounded_cochain_unit
    _ _ _ K

/-- Bounded-below étale hypercohomology in an arbitrary integer degree. -/
abbrev smallEtaleHypercohomologyPlus (n : ℤ) :
    DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X) ⥤
      AddCommGrpCat.{max (u + 1) v} :=
  smallEtaleDerivedSectionsPlus.{u, v, wS, wA} X ⋙
    DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max (u + 1) v} n

/-- The same cohomology read from total derived global sections. -/
abbrev smallEtaleHypercohomologyTotal (n : ℤ) :
    DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X) ⥤
      AddCommGrpCat.{max (u + 1) v} :=
  DerivedCategory.Plus.ι ⋙ smallEtaleTotalDerivedSections.{u, v, wS, wA} X ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{max (u + 1) v} n

/-- The two whole-complex hypercohomology readers agree naturally. -/
def smallEtaleHypercohomologyComparison (n : ℤ) :
    smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n ≅
      smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n :=
  (smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusUnboundedHomologyIso
    (smallEtaleAb_exists_quasiIso_isKInjective.{u, v} X)
    (smallEtaleTotalDerivedSections.{u, v, wS, wA} X)
    (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SmallEtaleAbSheaves.{u, v} X) (ComplexShape.up ℤ))) n

/-- The comparison commutes with maps of bounded-below derived complexes. -/
@[reassoc]
theorem smallEtaleHypercohomologyComparison_naturality (n : ℤ)
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    (smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n).map f ≫
        (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.app L =
      (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.app K ≫
        (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map f :=
  (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.naturality f

/-- The original termwise global-sections cohomology maps into total hypercohomology. -/
def smallEtaleTermwiseCohomologyUnit
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) (n : ℤ) :
    (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj).homology n ⟶
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).obj
        (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{max (u + 1) v} n).inv.app _ ≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{max (u + 1) v} n).map
      ((smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K)

/-- Maps of the original complexes preserve the termwise cohomology-unit readout. -/
@[reassoc]
theorem smallEtaleTermwiseCohomologyUnit_naturality
    {K L : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)}
    (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
        (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f.hom) n ≫
      smallEtaleTermwiseCohomologyUnit.{u, v, wS, wA} X L n =
    smallEtaleTermwiseCohomologyUnit.{u, v, wS, wA} X K n ≫
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map
        (DerivedCategory.Plus.Q.map f) := by
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{max (u + 1) v} n
  let φ (M : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) :=
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{max (u + 1) v} n).inv.app
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M.obj)
  have hφ :=
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{max (u + 1) v} n).inv.naturality
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom)
  change HomologicalComplex.homologyMap
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom) n ≫ φ L = φ K ≫
    H.map (DerivedCategory.Q.map
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom)) at hφ
  have hu := congrArg (fun g => H.map g)
    ((smallEtaleTermwiseToTotal.{u, v, wS, wA} X).naturality f)
  simp only [Functor.map_comp] at hu
  change H.map (DerivedCategory.Q.map
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom)) ≫
      H.map ((smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app L) =
    H.map ((smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K) ≫
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map
        (DerivedCategory.Plus.Q.map f) at hu
  change HomologicalComplex.homologyMap
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom) n ≫
      (φ L ≫ H.map ((smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app L)) =
    (φ K ≫ H.map ((smallEtaleTermwiseToTotal.{u, v, wS, wA} X).app K)) ≫
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map
        (DerivedCategory.Plus.Q.map f)
  rw [← Category.assoc, hφ, Category.assoc, hu, ← Category.assoc]

end MathlibExt.AlgebraicGeometry
