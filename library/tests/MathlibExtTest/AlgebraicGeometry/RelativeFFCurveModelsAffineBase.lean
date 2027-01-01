/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeFFCurveModelsAffineBase

/-! # Tests for the global perfectoid base of an affine perfectoid base -/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry
open AffinePerfectoidVSite LocalWittCoefficientFields RelativeFarguesFontaineRings
open RelativePerfectoidBases WantedExt.AlgebraicGeometry.RelativeFFCurves

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E) (S : Base p C)

-- At the identity point the scalars are the original residue-field algebra map.
example (a : Residue p E) :
    (affineRelativeBase p C S).space.coefficients S.pair
      ((affineRelativeBase p C S).comparison.hom.hom.app (op S.pair)
        (affinePoint p (𝟙 S.pair))) a = algebraMap (Residue p E) S.pair.plus a := by
  rw [(affineRelativeBase p C S).normalized]
  rfl

-- At any other affine point they are carried along the map of plus rings.
example {P : Affine p} (f : P ⟶ S.pair) (a : Residue p E) :
    ((affineRelativeBase p C S).space.coefficients P
      ((affineRelativeBase p C S).comparison.hom.hom.app (op P) (affinePoint p f)) a : P.ring) =
        f.hom (algebraMap (Residue p E) S.pair.plus a) := by
  rw [(affineRelativeBase p C S).normalized]
  rfl
