/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.UntiltingScalarLift

/-!
# Tests for the local-field scalar lift

For a prime `p`, a mixed-characteristic local field `E` with coefficient data `C`, and a marked
untilt `T` of a base `S`, check that `scalarLift p C T` has type `ScalarLift p C S T` without
an `AffineRealization` argument. After theta its map sends every `x : E.field` to the given
scalar action; on each Cohen scalar its integral embedding equals the marked Witt embedding.
-/

noncomputable section

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open WantedExt.AlgebraicGeometry.UntiltingDivisors

example : (p : ℕ) → [Fact p.Prime] → {E : MixedField p} → (C : CoefficientData p E) →
    {S : Base p C} → (T : Untilting p C S) → ScalarLift p C S T := @scalarLift

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S)

example (x : E.field) : thetaPlusToRing p T.affine.pair ((scalarLift p C T).map x) =
    algebraMap E.field T.affine.pair.ring x :=
  RingHom.congr_fun (scalarLift p C T).theta x

example (w : WittVector p (Residue p E)) :
    integerEmbedding p C T (scalarLift p C T) (C.cohen w) =
      wittEmbedding p C S T (WittVector.map (algebraMap (Residue p E) S.pair.plus) w) :=
  ((scalarLift p C T).balanced w).symm
