/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Condensed.SolidFpUnitFunctor

/-!
# The object and both scalar components of the coefficient-unit functor

For prime `p` and a pseudouniformizer `π` dividing `p` on the affine untilting `P`, take the
seven models as inputs to `fpUnitFunctor`. The first example checks that the unique source
object maps to `V.object` by definition. The second checks that for every scalar `r` the first
component is `S.map r` times the DG identity and the homotopy component is zero.
-/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels SolidWeakPerfectModels
open FrobeniusModuleHomModels FrobeniusCoefficientUnit SolidFpScalarModels
open SolidOverconvergentRHModels
open WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))
  (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)
  (E : Enhancement p P π h M F) (U : UnitInductionModel p P π M)
  (A : CompactUnit p P π h M F U) (V : AlmostUnit p P π h M F U A)
  (S : FpScalarModel p P π)

example (x : SourceCoefficient p P) :
    letI _phiCategory := E.category
    (fpUnitFunctor p P π h M F E U A V S).functor.obj x = V.object := rfl

example (r : FpFunctions p P) :
    letI _phiCategory := E.category
    let B := fpUnitFunctor p P π h M F E U A V S
    let f := B.functor.dgMap 0 (show DGHom (C := SourceCoefficient p P) Integers.{1} 0
      PUnit.unit PUnit.unit from scalarEnd (FpFunctions p P) r)
    let z := ((eqToHom (E.hom_fixed V.object V.object)).f 0) f
    (first p P π h M F V.object V.object 0).hom z =
      S.map r • dgId (TorsionRing p P π) V.object.module ∧
      (second p P π h M F V.object V.object 0).hom z = 0 := by
  let B := fpUnitFunctor p P π h M F E U A V S
  exact ⟨B.scalar_first r, B.scalar_second r⟩

#print axioms fpUnitFunctor
