/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HitchinCharacteristicSections
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies

universe u

variable {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}

-- The rank-two trace has the positive sign in every affine twisted frame.
example (E : TwistedBundle X L 2) (F : AffineTwistedFrame E U) :
    (F.powerBasis 1).repr
      (((traceSection (characteristicSections X L 2 E)).val.app (op U)).hom (1 : Γ(X, U))) () =
        (LinearMap.toMatrix F.basis F.basis (framedEnd E F)).trace := by
  unfold traceSection
  rw [(characteristicSections X L 2 E).local_normalization U F 1 (by decide),
    Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, pow_one, neg_one_mul]
  rfl

-- In rank zero all positive degrees vanish as structure-module morphisms.
example (E : TwistedBundle X L 0) (n : ℕ) :
    (characteristicSections X L 0 E).coefficient (n + 1) = 0 :=
  (characteristicSections X L 0 E).higher_zero _ (Nat.succ_pos _)
