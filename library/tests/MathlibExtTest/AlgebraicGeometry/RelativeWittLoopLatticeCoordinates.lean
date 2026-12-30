/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittLoopLatticeCoordinates

/-!
# Invariance of Witt lattice coordinates under positive loops
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry (loopLatticeCoordinates)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  {B : Type} [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] {pi : B}
  {n : ℕ} (D : ScalarExtension p k B pi n) (P : PointRealization B n)
  (A : MatrixAction p k B pi n D) (C : CoefficientData p k B pi)

example (R : PerfectAlgebra p k) (g : LoopPoints p k B pi n P R) (h : PositivePoints p k B n P R) :
    letI := P.group
    let O := loopLatticeCoordinates p k B pi n D P A C
    O.map.app R (ULift.up (g * (positiveToLoop p k B pi (scheme B n)).app R h)) =
      O.map.app R (ULift.up g) := by
  let _ := P.group
  intro O
  let ι : integralAlgebra p k B R ⟶ rationalAlgebra p k B pi R :=
    CommAlgCat.ofHom (X := integralAlgebra p k B R) (Y := rationalAlgebra p k B pi R)
      { __ := algebraMap (Integral p k B R) (Rational p k B pi R), commutes' := fun _ ↦ rfl }
  let q : LoopPoints p k B pi n P R →* GL (Fin n) (Rational p k B pi R) :=
    (P.points.hom.app (rationalAlgebra p k B pi R)).hom
  have hι : q ((positiveToLoop p k B pi (scheme B n)).app R h) =
      Matrix.GeneralLinearGroup.map (algebraMap (Integral p k B R) (Rational p k B pi R))
        (positiveMatrix p k B n P R h) :=
    congrArg (fun u ↦ u h) (P.points.hom.naturality ι)
  apply ULift.ext
  refine (O.normalized R _).trans (Eq.trans ?_ (O.normalized R _).symm)
  change A.act R (q (g * _)) (A.standard R) = A.act R (q g) (A.standard R)
  rw [map_mul, hι, A.mul, A.positive_standard]

#print axioms loopLatticeCoordinates
