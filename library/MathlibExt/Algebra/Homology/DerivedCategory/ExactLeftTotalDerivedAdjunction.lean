/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerivedPostcomposition
public import MathlibExt.Algebra.Homology.Adjunction.MapCochainComplex
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# An exact left adjoint and the total right derivation of its right adjoint

An adjunction of additive functors first induces an adjunction on cochain complexes,
then on their homotopy categories. Exactness identifies the left functor on derived
categories. K-injective models make the right derivation absolute under
postcomposition, providing the remaining dictionary for the derived adjunction.

Only the source of the right functor needs a Grothendieck abelian hypothesis. The
complexes are indexed by all integers, with arbitrary tails.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

universe uC uD vC vD wC wD wGD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  [IsGrothendieckAbelian.{wGD} D]
  {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- An exact left adjoint is adjoint to the total right derivation of its right adjoint.

For `h : L ⊣ G`, the left functor is `L.mapDerivedCategory`. The right functor is
the total right derivation of the homotopy-category prolongation of `G`, followed
by the derived localization of `C`. Both functors act on full derived categories.
-/
def Adjunction.totalRightDerivedOfExactLeft (h : L ⊣ G) :
    L.mapDerivedCategory ⊣
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).
        totalRightDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso D (ComplexShape.up ℤ)) := by
  let c := ComplexShape.up ℤ
  let Q₀C := HomotopyCategory.quotient C c
  let Q₀D := HomotopyCategory.quotient D c
  let H₀C := HomologicalComplex.homotopyEquivalences C c
  let H₀D := HomologicalComplex.homotopyEquivalences D c
  let Lh := L.mapHomotopyCategory c
  let Gh := G.mapHomotopyCategory c
  letI : CatCommSq (L.mapHomologicalComplex c) Q₀C Q₀D Lh :=
    ⟨(L.mapHomotopyCategoryFactors c).symm⟩
  letI : CatCommSq (G.mapHomologicalComplex c) Q₀D Q₀C Gh :=
    ⟨(G.mapHomotopyCategoryFactors c).symm⟩
  let ah : Lh ⊣ Gh :=
    h.mapCochainComplex.localization Q₀C H₀C Q₀D H₀D Lh Gh
  let QC := DerivedCategory.Qh (C := C)
  let QD := DerivedCategory.Qh (C := D)
  let WC := HomotopyCategory.quasiIso C c
  let WD := HomotopyCategory.quasiIso D c
  let LF := L.mapDerivedCategory
  let FG := Gh ⋙ QC
  let RG := FG.totalRightDerived QD WD
  let α := L.mapDerivedCategoryFactorsh.hom
  let β := FG.totalRightDerivedUnit QD WD
  letI : LF.IsLeftDerivedFunctor α WC :=
    Functor.isLeftDerivedFunctor_of_inverts WC LF L.mapDerivedCategoryFactorsh
  letI : RG.IsRightDerivedFunctor β WD := by
    dsimp only [RG, β]
    infer_instance
  letI : (LF ⋙ RG).IsLeftDerivedFunctor
      ((Functor.associator QC LF RG).inv ≫ Functor.whiskerRight α RG) WC :=
    Functor.isLeftDerivedFunctor_of_inverts WC (LF ⋙ RG)
      ((Functor.associator QC LF RG).symm ≪≫
        isoWhiskerRight L.mapDerivedCategoryFactorsh RG)
  letI : (RG ⋙ LF).IsRightDerivedFunctor
      (Functor.whiskerRight β LF ≫ (Functor.associator QD RG LF).hom) WD :=
    Functor.isRightDerivedFunctor_postcompose_of_kInjective_models FG RG β LF
  exact ah.derived WC WD α β

end CategoryTheory
