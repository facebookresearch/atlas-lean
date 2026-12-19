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
The received public resolution readers use these canonical comparisons.
The historical resolution implementation also cited
`StacksFrontier/Homology/DerivedIndexing/Basic.lean` and the
`RightDerivedFunctorInjective/Leray.lean` file at the same revision and licence.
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
def rightDerivedFunctorPlusSingleUnit (n : ℤ) :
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
  letI : PreservesFiniteLimits G := Limits.preservesFiniteLimits_of_natIso e.symm
  have hinj (I : C) [Injective I] : IsIso (η.app I) := by
    have (n : ℤ) :
        Injective (((HomotopyCategory.Plus.singleFunctor C 0).obj I).obj.as.X n) := by
      change Injective (((CochainComplex.singleFunctor C 0).obj I).X n)
      infer_instance
    letI hunit : IsIso (F.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.singleFunctor C 0).obj I)) := by infer_instance
    dsimp only [η, rightDerivedFunctorPlusSingleUnit, RightDerivedFunctorPlusSingle.singleUnit,
      NatTrans.comp_app,
      whiskerLeft_app, whiskerRight_app]
    infer_instance
  let P := injectiveResolution A
  letI : Injective (P.cocomplex.X 0) := P.injective 0
  letI : Injective (P.cocomplex.X 1) := P.injective 1
  letI : IsIso (η.app (P.cocomplex.X 0)) := hinj _
  letI : IsIso (η.app (P.cocomplex.X 1)) := hinj _
  letI hη : IsIso (η.app A) :=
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
  letI : IsIso (a ≫ m ≫ b) := hfac ▸ hη
  letI : IsIso (m ≫ b) := IsIso.of_isIso_comp_left a (m ≫ b)
  exact IsIso.of_isIso_comp_right m b

/-- For a left exact functor, the singleton unit
`F ⟶ H⁰(R⁺F(single 0 -))` is an isomorphism. -/
theorem rightDerivedFunctorPlusSingleUnit_zero_isIso [PreservesFiniteLimits F] :
    IsIso (F.rightDerivedFunctorPlusSingleUnit 0) := by
  letI : ∀ A, IsIso ((F.rightDerivedFunctorPlusSingleUnit 0).app A) := by
    intro A
    letI := F.isIso_rightDerivedFunctorPlusUnit_single_homology_zero A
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
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  exact (asIso (F.rightDerivedFunctorPlusSingleUnit 0)).symm

/-- Composing the unit `F ⟶ H⁰(R⁺F(-[0]))` with the degree-zero identification
`H⁰(R⁺F(-[0])) ≅ F` gives the identity natural transformation of `F`. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_zeroIso [PreservesFiniteLimits F] :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ F.rightDerivedFunctorPlusZeroIso.hom = 𝟙 F := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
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
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  apply (cancel_epi (F.rightDerivedFunctorPlusSingleUnit 0)).1
  rw [F.rightDerivedFunctorPlusSingleIso_zero_unit,
    F.rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso]

open HomologicalComplex

/-- **Singleton comparison and unit.** The comparison \(H^0(R^+F(X[0]))\cong R^0F(X)\) sends the
singleton unit to the ordinary augmentation \(F(X)\to R^0F(X)\).

Source: derived here. -/
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom = F.toRightDerivedZero := by
  exact F.rightDerivedFunctorPlusSingleIso_zero_unit

/-- **Singleton-unit source.** The coefficient source chart identifies the degree-zero cohomology
of the mapped singleton with \(F(X)\).

Source: derived here. -/
abbrev rightDerivedFunctorPlusSingleUnitZeroSourceIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
          DerivedCategory.Plus.homologyFunctor D 0 ≅ F :=
  by exact RightDerivedFunctorPlusSingle.singleUnitSourceIso F 0

/-- **Singleton-unit target.** The derived target chart identifies the degree-zero cohomology of
the derived singleton with \(H^0(R^+F(X[0]))\).

Source: derived here. -/
abbrev rightDerivedFunctorPlusSingleUnitZeroTargetIso :
    HomotopyCategory.Plus.singleFunctor C 0 ⋙
        (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
          DerivedCategory.Plus.homologyFunctor D 0 ≅
      DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D 0 :=
  by exact RightDerivedFunctorPlusSingle.singleUnitTargetIso F 0

/-- **Unit on a singleton.** The source and target charts conjugate \(H^0(\eta_F)\) to the
ordinary augmentation after the singleton comparison.

Source: derived here. -/
theorem rightDerivedFunctorPlusUnith_single_zero_comp_singleIso (A : C) :
    (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app A ≫
      (DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
      (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app A ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom.app A =
      F.toRightDerivedZero.app A := by
  have h := congrArg (fun τ => τ.app A) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  simpa only [rightDerivedFunctorPlusSingleUnit, rightDerivedFunctorPlusSingleUnitZeroSourceIso,
    rightDerivedFunctorPlusSingleUnitZeroTargetIso, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Category.assoc] using h

/-- **Augmentation of a supplied resolution.** For any injective resolution \(P\) of \(X\), the
singleton unit and degree-zero comparison give the homology class of the same augmentation
\(X\to P^0\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution
    (A : C) (P : InjectiveResolution A) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫
        (P.isoRightDerivedObj F 0).hom =
      P.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex)).hom := by
  have h := congrArg (fun τ => τ.app A)
    (F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero)
  simp only [NatTrans.comp_app] at h
  rw [← Category.assoc, h, P.toRightDerivedZero_eq F]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Object naturality of the unit.** A morphism \(f:X\to Y\) commutes with the singleton unit
followed by the ordinary degree-zero comparison.

Source: derived here. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_naturality
    {A B : C} (f : A ⟶ B) :
    F.map f ≫ (F.rightDerivedFunctorPlusSingleUnit 0).app B ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app B =
      (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫ (F.rightDerived 0).map f := by
  have hA := congrArg (fun τ => τ.app A) (F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero)
  have hB := congrArg (fun τ => τ.app B) (F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero)
  simp only [NatTrans.comp_app] at hA hB
  calc
    _ = F.map f ≫ F.toRightDerivedZero.app B := by rw [hB]
    _ = F.toRightDerivedZero.app A ≫ (F.rightDerived 0).map f :=
      F.toRightDerivedZero.naturality f
    _ = _ := by rw [← hA, Category.assoc]

/-- **Naturality of the resolution reader.** A resolution morphism \(\varphi:P\to Q\) over
\(f:X\to Y\) gives the same degree-zero homology square under both supplied resolution
readers.

Source: derived here. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution_naturality
    {A B : C} (f : A ⟶ B) (P : InjectiveResolution A) (Q : InjectiveResolution B)
    (φ : InjectiveResolution.Hom P Q f) :
    F.map f ≫ (F.rightDerivedFunctorPlusSingleUnit 0).app B ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app B ≫ (Q.isoRightDerivedObj F 0).hom =
      (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫ (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 := by
  have hA := congrArg (fun τ => τ.app A) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  have hB := congrArg (fun τ => τ.app B) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  simp only [NatTrans.comp_app] at hA hB
  have hP : (F.rightDerived 0).map f ≫ (Q.isoRightDerivedObj F 0).hom =
      (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f P Q φ.hom
      (by simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero) F 0
  calc
    _ = F.map f ≫ F.toRightDerivedZero.app B ≫ (Q.isoRightDerivedObj F 0).hom := by
      simpa only [Category.assoc] using
        congrArg (fun k => F.map f ≫ k ≫ (Q.isoRightDerivedObj F 0).hom) hB
    _ = F.toRightDerivedZero.app A ≫ (F.rightDerived 0).map f ≫
        (Q.isoRightDerivedObj F 0).hom := by
      rw [← Category.assoc, ← F.toRightDerivedZero.naturality f, Category.assoc]
    _ = F.toRightDerivedZero.app A ≫ (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 := by rw [hP]
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun k => k ≫ (P.isoRightDerivedObj F 0).hom ≫
          homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0) hA.symm

section LeftExact

variable [PreservesFiniteLimits F]

/-- **Two degree-zero comparisons.** For left-exact \(F\), the resolution comparison
\(H^0(R^+F(X[0]))\cong R^0F(X)\) equals the comparison normalized by the singleton unit.

Source: derived here. -/
theorem rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso :
    F.rightDerivedFunctorPlusSingleIso 0 = F.rightDerivedFunctorPlusSingleZeroIso := by
  letI := F.rightDerivedFunctorPlusSingleUnit_zero_isIso
  apply Iso.ext
  apply (cancel_epi (F.rightDerivedFunctorPlusSingleUnit 0)).1
  rw [F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero,
    F.rightDerivedFunctorPlusSingleUnit_comp_singleZeroIso]

/-- **Comparison with the coefficient functor.** For left-exact \(F\), the singleton comparison
followed by \(R^0F\cong F\) is the inverse of the singleton unit.

Source: derived here. -/
theorem rightDerivedFunctorPlusSingleIso_zero_trans_rightDerivedZeroIsoSelf :
    F.rightDerivedFunctorPlusSingleIso 0 ≪≫ F.rightDerivedZeroIsoSelf =
      F.rightDerivedFunctorPlusZeroIso := by
  rw [F.rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso,
    rightDerivedFunctorPlusSingleZeroIso]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Unit-comparison cancellation.** The singleton unit, the degree-zero comparison and
\(R^0F\cong F\) compose to \(\mathrm{id}_F\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_comp_self :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ (F.rightDerivedFunctorPlusSingleIso 0).hom ≫
      F.rightDerivedZeroIsoSelf.hom = 𝟙 F := by
  rw [← Category.assoc, F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero]
  exact F.rightDerivedZeroIsoSelf_inv_hom_id

end LeftExact

end CategoryTheory.Functor
