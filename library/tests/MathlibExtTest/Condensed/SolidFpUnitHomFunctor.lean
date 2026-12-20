/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Condensed.SolidFpUnitHomFunctor

/-! # Values and signed action of the Frobenius unit-Hom functor -/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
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
  (S : FpScalarModel p P π) (B : UnitFunctor p P π h M F E U A V S)

-- The source object gives the full Hom complex from the prescribed unit.
example (X : PhiObject p P π h M F) (x : SourceCoefficient p P) :
    letI := E.category
    let R := fpUnitHomFunctor p P π h M F E U A V S B
    (R.functor.obj X).toEnrichedFunctor.obj (op x) = dgHomComplex Integers.{1} V.object X := by
  let := E.category
  change dgHomComplex Integers.{1} (B.functor.obj x) X = _
  rw [B.object_eq x]

-- In degrees i and n the action includes the Koszul sign, including for negative degrees.
example (X Y : PhiObject p P π h M F) (x : SourceCoefficient p P) (i n : ℤ) :
    letI := E.category
    let R := fpUnitHomFunctor p P π h M F E U A V S B
    ∀ (a : DGHom Integers.{1} n X Y) (g : DGHom Integers.{1} i (B.functor.obj x) X),
      ((DGFunctor.dgApp Integers.{1} n (op x) (R.functor.dgMap n a) : Cochain _ _ n).v
        i (i + n) rfl).hom g = (i * n).negOnePow • dgComp Integers.{1} g a rfl := by
  let := E.category
  intro R a g
  rw [eq_of_heq (R.components X Y n a (op x))]
  exact dgPostcomp_v Integers.{1} (B.functor.obj x) a i (i + n) rfl g

#print axioms fpUnitHomFunctor
