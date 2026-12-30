/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

/-!
# Lattice coordinates of relative Witt loops

The orbit map takes values in the lattice presheaf before sheafification.
Its coefficient data are part of the prescribed interface; the point realization
and the compatible matrix action already suffice for the construction.

Source: Zhu, arXiv:1407.8519v3, formula (0.1.2), pp. 2--3,
Sections 0.5 and 1.2.1, pp. 6--9, Theorems 0.1 and 1.4,
and Proposition 1.20, p. 16.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
  (n : ℕ) (D : ScalarExtension p k B pi n)
  (P : PointRealization B n) (A : MatrixAction p k B pi n D)

-- Keep the coefficient argument `C` and its name in the prescribed interface.
set_option linter.unusedVariables false in
/-- The natural map on loops is their original matrix-translated standard lattice. -/
public def loopLatticeCoordinates (C : CoefficientData p k B pi) :
    OrbitCoordinates p k B pi n P D A where
  map :=
    { app R := ↾fun g ↦ ULift.up (loopLattice p k B pi n P D A R g.down)
      naturality {R S} f := by
        let φ : rationalAlgebra p k B pi R ⟶ rationalAlgebra p k B pi S := by
          refine CommAlgCat.ofHom (X := rationalAlgebra p k B pi R)
            (Y := rationalAlgebra p k B pi S) { __ := rationalMap p k B pi f, commutes' := ?_ }
          intro b
          change rationalMap p k B pi f (algebraMap _ _ (coefficient p k B R b)) =
            algebraMap _ _ (coefficient p k B S b)
          rw [rationalMap_unit, integralMap_coefficient]
        apply ConcreteCategory.hom_ext
        intro g
        apply ULift.ext
        change loopLattice p k B pi n P D A S _ = D.map f (loopLattice p k B pi n P D A R g.down)
        rw [loopLattice, loopLattice, A.naturality, A.standard_naturality]
        exact congrArg (fun m ↦ A.act S m (A.standard S))
          (congrArg (fun h ↦ h g.down) (P.points.hom.naturality φ)) }
  normalized _ _ := rfl

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
