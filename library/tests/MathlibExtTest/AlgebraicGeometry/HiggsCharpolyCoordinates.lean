/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsCharpolyCoordinates
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies

universe u

variable {X : Scheme.{u}} {L : X.Modules} {U : X.Opens} {r : ℕ}
  {E : TwistedBundle X L r} (F : AffineTwistedFrame E U)

-- The constant section in degree zero is one, even at rank zero.
example : F.localCoefficient 0 = (1 : Γ(X, U)) := by
  have h : (framedCharpoly E F).coeff r = 1 := by
    nontriviality Γ(X, U)
    unfold framedCharpoly
    simpa only [Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      using (LinearMap.toMatrix F.basis F.basis (framedEnd E F)).charpoly_monic.leadingCoeff
  rw [AffineTwistedFrame.localCoefficient, Nat.sub_zero, h, pow_zero, mul_one, one_smul]
  rfl

-- In the last degree the two signs cancel to give the determinant.
example : F.localCoefficient r =
    (LinearMap.toMatrix F.basis F.basis (framedEnd E F)).det • localPower L U (F.lineBasis ()) r := by
  rw [AffineTwistedFrame.localCoefficient, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin]
  rfl
