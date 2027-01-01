/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Condensed.FrobeniusModuleEnhancement

/-! # Hom complexes, signs and the forgetful functor of the Frobenius module enhancement -/

open CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels FrobeniusModuleHomModels
open WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))
  (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)

-- The Hom complexes are the native fibres.
example (X Y : PhiObject p P π h M F) :
    letI := (phiEnhancement p P π h M F).category
    dgHomComplex Integers.{1} X Y = mappingComplex p P π h M F X Y :=
  (phiEnhancement p P π h M F).hom_fixed X Y

-- For a first factor of degree one, the second component of a composite has a minus sign.
example (X Y Z : PhiObject p P π h M F) (j n : ℤ) (e : 1 + j = n) :
    let E := phiEnhancement p P π h M F
    letI := E.category
    ∀ (a : DGHom Integers.{1} 1 X Y) (b : DGHom Integers.{1} j Y Z),
    let fa := (first p P π h M F X Y 1).hom (((eqToHom (E.hom_fixed X Y)).f 1) a)
    let sa := (second p P π h M F X Y 1).hom (((eqToHom (E.hom_fixed X Y)).f 1) a)
    let fb := (first p P π h M F Y Z j).hom (((eqToHom (E.hom_fixed Y Z)).f j) b)
    let sb := (second p P π h M F Y Z j).hom (((eqToHom (E.hom_fixed Y Z)).f j) b)
    (second p P π h M F X Z n).hom
        (((eqToHom (E.hom_fixed X Z)).f n) (dgComp Integers.{1} a b e)) =
      dgComp (C := Underlying p P π M) Integers.{1} sa fb (by omega) -
        dgComp (C := Underlying p P π M) Integers.{1} ((phiFunctor p P π h M F).dgMap 1 fa) sb
          (by omega) := by
  have sign {A : Type 1} [AddCommGroup A] (x y : A) : x + (1 : ℤ).negOnePow • y = x - y := by
    simp [sub_eq_add_neg]
  exact fun a b ↦
    ((phiEnhancement p P π h M F).composition_second X Y Z 1 j n a b e).trans (sign _ _)

-- Forgetting the second component is a DG functor to the underlying modules.
noncomputable example :
    letI := (phiEnhancement p P π h M F).category
    EnrichedFunctor (CochainComplex (ModuleCat.{1} Integers.{1}) ℤ) (PhiObject p P π h M F)
      (Underlying p P π M) :=
  let E := phiEnhancement p P π h M F
  letI := E.category
  EnrichedFunctor.ofDGMap (fun X ↦ X.module)
    (fun {X Y} n ↦ ((eqToHom (E.hom_fixed X Y) ≫ CochainComplex.mappingCocone.fst _).f n).hom)
    (fun {X Y} n a ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((eqToHom (E.hom_fixed X Y) ≫ CochainComplex.mappingCocone.fst _).comm n (n + 1)).symm) a)
    E.identity_first (fun {X Y Z i j n} a b e ↦ E.composition_first X Y Z i j n a b e)

#print axioms phiEnhancement
