/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CubeBundle

/-!
# The seven factors of the cube bundle
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries ProjectiveLineSystems SchemeModulesTensor
open scoped CategoryTheory.MonObj

universe u

-- Expand the group law using pairing and multiplication. Only the three pair sums are dualized.
example {S : Scheme.{u}} (A : Over S) [GrpObj A] [IsCommMonObj A] (L : LineBundle A.left) :
    let X := (A ⊗ A) ⊗ A
    let x := fst (A ⊗ A) A ≫ fst A A
    let y := fst (A ⊗ A) A ≫ snd A A
    let z := snd (A ⊗ A) A
    let add (a b : X ⟶ A) := lift a b ≫ μ[A]
    let P (m : X ⟶ A) := (Scheme.Modules.pullback m.left).obj L.val
    let D (m : X ⟶ A) := FractionDescent.quotientModule (P m) (structureModule X.left)
    let T := moduleTensor X.left
    (cubeBundle A L).val =
      T (T (T (P x) (P y)) (T (P z) (P (add (add x y) z))))
        (T (D (add x y)) (T (D (add x z)) (D (add y z)))) := rfl
