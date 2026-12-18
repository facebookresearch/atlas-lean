/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceAcyclicIsoCoherence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing
public import MathlibExtTest.Algebra.Category.ModuleCat.NoninjectiveExactSourceReaderTests

/-!
# An exact coefficient makes noninjective-preserving restriction comparisons invertible

The original restriction from ZMod 3 modules to integers still fails to
preserve injectives. The native exact integer forgetful functor is nevertheless
acyclic in every positive degree. Consequently the same normalized source
comparison is a natural isomorphism in every degree.

The native single complex retains its nonzero original coefficient in degree
two. Its degree-zero reader passes through the comparison and returns through
the inverse before any coordinate interpretation. Source-injective acyclicity
is earned from the existing exact-coefficient vanishing theorem.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ExactCoefficientNoninjectiveRestrictionIso

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open ThreeTargetsNonflatPresentation NoninjectiveExactSourceReader
open CategoryTheory.Functor.RightDerived

/-- The coefficient functor is the same native exact integer forgetful functor. -/
abbrev F : C ⥤ AddCommGrpCat.{0} := ThreeTargetsNonflatPresentation.H

/-- The source coefficient is the actual exact restriction followed by this functor. -/
abbrev P₀ : C₃ ⥤ AddCommGrpCat.{0} := NoninjectiveExactSourceReader.S ⋙ F

/-- Positive-degree vanishing is the existing exact-coefficient theorem. -/
theorem exactCoefficient_positive_zero (n : ℕ) (M : C) :
    IsZero ((F.rightDerived (n + 1)).obj M) :=
  Functor.rightDerived_vanishesAbove_zero_of_exact F (n + 1) (Nat.succ_pos n) M

/-- The precise acyclicity condition is earned without injective preservation of restriction. -/
theorem restriction_exactCoefficient_acyclic :
    ∀ I : C₃, Injective I → ∀ n : ℕ,
      IsZero ((F.rightDerived (n + 1)).obj (NoninjectiveExactSourceReader.S.obj I)) := by
  intro I _ n
  exact exactCoefficient_positive_zero n _

/-- This comparison Iso is the original canonical map, in every degree. -/
def comparisonIso (n : ℕ) : P₀.rightDerived n ≅ NoninjectiveExactSourceReader.S ⋙
    F.rightDerived n :=
  rightDerivedExactSourceIso NoninjectiveExactSourceReader.S P₀ F (Iso.refl P₀)
    restriction_exactCoefficient_acyclic n

/-- The exact same source functor still does not preserve injectives. -/
theorem restriction_still_not_preservesInjectives :
    ¬ NoninjectiveExactSourceReader.S.PreservesInjectiveObjects :=
  S_not_preservesInjectiveObjects

/-- The forward comparison remains the acyclicity-independent canonical map. -/
theorem comparisonIso_hom (n : ℕ) : (comparisonIso n).hom =
    rightDerivedExactSourceMap NoninjectiveExactSourceReader.S P₀ F (𝟙 P₀) n := rfl

/-- The inverse retains the native source degree-zero normalization. -/
theorem comparisonIso_inv_zero :
    (comparisonIso 0).inv ≫ P₀.rightDerivedZeroIsoSelf.hom =
      (precompTargetZeroIso NoninjectiveExactSourceReader.S F).hom := by
  simpa only [Iso.refl_inv, Category.comp_id] using
    rightDerivedExactSourceIso_inv_zero_normalization NoninjectiveExactSourceReader.S P₀ F
      (Iso.refl P₀) restriction_exactCoefficient_acyclic

/-- The original single complex has the native homology chart on its exact coefficient. -/
def homologyIso : ((P₀.mapHomologicalComplex (.up ℕ)).obj K).homology 2 ≅ P₀.obj Y :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.up ℕ) 2).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex P₀ (.up ℕ) 2).app Y) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.up ℕ) 2 (P₀.obj Y)

/-- The cochain class is the same literal nonzero coefficient before readout. -/
def classOne : ((P₀.mapHomologicalComplex (.up ℕ)).obj K).homology 2 :=
  homologyIso.inv (1 : ZMod 3)

/-- The original reader uses the native source degree-zero unit. -/
def reader : ((P₀.mapHomologicalComplex (.up ℕ)).obj K).homology 2 ⟶
    (P₀.rightDerived 0).obj Y := homologyIso.hom ≫ P₀.toRightDerivedZero.app Y

/-- Its original unit characteristic retains the native chart. -/
theorem reader_characteristic : reader ≫ P₀.rightDerivedZeroIsoSelf.hom.app Y =
    homologyIso.hom := by
  change (homologyIso.hom ≫ P₀.rightDerivedZeroIsoSelf.inv.app Y) ≫
    P₀.rightDerivedZeroIsoSelf.hom.app Y = homologyIso.hom
  simp only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id]

/-- The original reader has the nonzero coefficient one as its value after the native chart. -/
theorem reader_classOne_nonzero : reader classOne ≠ 0 := by
  intro h
  have hc := congrArg (fun f => f classOne) reader_characteristic
  change P₀.rightDerivedZeroIsoSelf.hom.app Y (reader classOne) =
    homologyIso.hom classOne at hc
  have hi := congrArg (fun f : P₀.obj Y ⟶ P₀.obj Y => f (1 : ZMod 3))
    homologyIso.inv_hom_id
  change homologyIso.hom classOne = (1 : ZMod 3) at hi
  rw [h, map_zero, hi] at hc
  exact (by decide : (1 : ZMod 3) ≠ 0) hc.symm

/-- The inverse comparison returns the exact same original reader in degrees two and zero. -/
theorem reader_inverse_roundtrip :
    (reader ≫ (comparisonIso 0).hom.app Y) ≫ (comparisonIso 0).inv.app Y = reader := by
  simp only [Category.assoc, NatIso.hom_inv_id_app, Category.comp_id]

/-- The forward comparison retains the same nonzero original reader value. -/
theorem forward_reader_classOne_nonzero :
    (reader ≫ (comparisonIso 0).hom.app Y) classOne ≠ 0 := by
  intro h
  have hc := congrArg (fun f => f classOne) reader_inverse_roundtrip
  change (comparisonIso 0).inv.app Y ((reader ≫ (comparisonIso 0).hom.app Y) classOne) =
    reader classOne at hc
  rw [h, map_zero] at hc
  exact reader_classOne_nonzero hc.symm

end MathlibExtTest.ExactCoefficientNoninjectiveRestrictionIso
