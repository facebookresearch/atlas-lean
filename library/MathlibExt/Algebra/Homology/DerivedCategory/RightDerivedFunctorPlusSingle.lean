/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean`
(AxiomMath/Stacks, https://github.com/AxiomMath/Stacks,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source file carries no individual author or copyright notice.
Modification notice: the degree-zero exactness argument uses the common
singleton-unit helper chain; the public interface preserves every integer
singleton unit and every nonnegative ordinary right-derived comparison.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedSingleUnit

/-!
# Right-derived functors on singleton complexes

An object in degree zero is computed by its chosen injective resolution.
Extension by zero identifies the ordinary and bounded-below degree conventions.
The singleton unit is the natural map `F ⟶ single n ⋙ R⁺F ⋙ Hⁿ` obtained
from the derived unit and support-degree cohomology identification. In degree
zero, the singleton comparison carries this unit to `F ⟶ R⁰F`.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The degree-`n` cohomology of the bounded-below right-derived functor on an object placed
in degree zero is the ordinary `n`th right-derived functor, naturally in the object. -/
def rightDerivedFunctorPlusSingleIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅
      F.rightDerived n :=
  (RightDerivedFunctorPlusSingle.rightDerivedIso F n).symm

/-- The natural map `F ⟶ single n ⋙ R⁺F ⋙ Hⁿ` obtained from the derived unit
on an object concentrated in degree `n` and the support-degree cohomology identification. -/
abbrev rightDerivedFunctorPlusSingleUnit (n : ℤ) :
    F ⟶ DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D n :=
  RightDerivedFunctorPlusSingle.singleUnit F n

/-- A left exact functor induces an isomorphism on degree-zero cohomology
through the derived unit of a singleton. -/
theorem isIso_rightDerivedFunctorPlusUnit_single_homology_zero [PreservesFiniteLimits F]
    (A : C) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))) := by
  let η := F.rightDerivedFunctorPlusSingleUnit 0
  let G := DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D 0
  let e : G ≅ F := F.rightDerivedFunctorPlusSingleIso 0 ≪≫ F.rightDerivedZeroIsoSelf
  have : PreservesFiniteLimits G := Limits.preservesFiniteLimits_of_natIso e.symm
  have hinj (I : C) [Injective I] : IsIso (η.app I) := by
    have (n : ℤ) :
        Injective (((HomotopyCategory.Plus.singleFunctor C 0).obj I).obj.as.X n) := by
      change Injective (((CochainComplex.singleFunctor C 0).obj I).X n)
      infer_instance
    have hunit : IsIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj I)) := by infer_instance
    dsimp only [η, rightDerivedFunctorPlusSingleUnit,
      RightDerivedFunctorPlusSingle.singleUnit, NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  let P := injectiveResolution A
  have : Injective (P.cocomplex.X 0) := P.injective 0
  have : Injective (P.cocomplex.X 1) := P.injective 1
  have : IsIso (η.app (P.cocomplex.X 0)) := hinj _
  have : IsIso (η.app (P.cocomplex.X 1)) := hinj _
  have hη : IsIso (η.app A) :=
    RightDerivedFunctorPlusSingle.isIso_app_of_kernelFork
      P.ι_f_zero_comp_complex_d η P.isLimitKernelFork
  let m := (DerivedCategory.Plus.homologyFunctor D 0).map
    (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A))
  let a := (RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0).inv.app A
  let b := (RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0).hom.app A
  have hfac : η.app A = a ≫ m ≫ b := by
    dsimp only [η, rightDerivedFunctorPlusSingleUnit, RightDerivedFunctorPlusSingle.singleUnit,
      NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
  have : IsIso (a ≫ m ≫ b) := hfac ▸ hη
  have : IsIso (m ≫ b) := IsIso.of_isIso_comp_left a (m ≫ b)
  exact IsIso.of_isIso_comp_right m b

/-- For a left exact functor, the singleton unit
`F ⟶ H⁰(R⁺F(single 0 -))` is an isomorphism. -/
theorem rightDerivedFunctorPlusSingleUnit_zero_isIso [PreservesFiniteLimits F] :
    IsIso (F.rightDerivedFunctorPlusSingleUnit 0) := by
  have : ∀ A, IsIso ((F.rightDerivedFunctorPlusSingleUnit 0).app A) := by
    intro A
    have := F.isIso_rightDerivedFunctorPlusUnit_single_homology_zero A
    dsimp only [rightDerivedFunctorPlusSingleUnit, RightDerivedFunctorPlusSingle.singleUnit,
      NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app (F.rightDerivedFunctorPlusSingleUnit 0)

/-- The degree-zero cohomology of the derived singleton of a left exact functor, identified
with the value of the functor through its unit. -/
def rightDerivedFunctorPlusZeroIso [PreservesFiniteLimits F] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 ≅ F := by
  have := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).symm

/-- Composing the unit `F ⟶ H⁰(R⁺F(-[0]))` with the degree-zero identification
`H⁰(R⁺F(-[0])) ≅ F` gives the identity natural transformation of `F`. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_zeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ F.rightDerivedFunctorPlusZeroIso.hom = 𝟙 F := by
  have := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).hom_inv_id

/-- For a left exact functor `F`, the comparison `H⁰(R⁺F(-[0])) ≅ R⁰F` is the
identification with `F` induced by its singleton unit, followed by `F ≅ R⁰F`. -/
def rightDerivedFunctorPlusSingleZeroIso [PreservesFiniteLimits F] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 ≅ F.rightDerived 0 :=
  F.rightDerivedFunctorPlusZeroIso ≪≫ F.rightDerivedZeroIsoSelf.symm

/-- For a left exact functor `F`, composing the singleton unit
`F ⟶ H⁰(R⁺F(-[0]))` with the degree-zero comparison gives the canonical map `F ⟶ R⁰F`. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
        F.rightDerivedFunctorPlusSingleZeroIso.hom = F.toRightDerivedZero := by
  simp only [rightDerivedFunctorPlusSingleZeroIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, F.rightDerivedFunctorPlusSingleUnit_comp_zeroIso,
    Category.id_comp, rightDerivedZeroIsoSelf_inv]

/-- The comparison `H⁰(R⁺F(single 0 -)) ≅ R⁰F` carries the singleton unit
`F ⟶ H⁰(R⁺F(single 0 -))` to the canonical map `F ⟶ R⁰F`. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleIso_zero_unit :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom = F.toRightDerivedZero := by
  simpa only [rightDerivedFunctorPlusSingleUnit, rightDerivedFunctorPlusSingleIso,
    Iso.symm_hom] using
    RightDerivedFunctorPlusSingle.singleUnit_comp_rightDerivedIso_inv F

/-- For a left exact functor `F`, the comparison `H⁰(R⁺F(-[0])) ≅ R⁰F` computed
on an injective resolution equals the comparison induced by the singleton unit. -/
theorem rightDerivedFunctorPlusSingleIso_zero_eq [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleIso 0 = F.rightDerivedFunctorPlusSingleZeroIso := by
  apply Iso.ext
  have := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  apply (cancel_epi (F.rightDerivedFunctorPlusSingleUnit 0)).1
  rw [F.rightDerivedFunctorPlusSingleIso_zero_unit,
    F.rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso]

end CategoryTheory.Functor
