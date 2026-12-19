/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ShtukaPartialFrobeniusPartialFrobeniusModification

/-!
# Consequences of partial Frobenius modification
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ShtukaPartialFrobenius
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open WantedExt.AlgebraicGeometry.ShtukaPartialFrobenius

variable {p : ℕ} [Fact p.Prime] {X S : PrimeFieldScheme p}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [GeometricallyConnected X.hom] [Smooth S.hom]

example (A : Shtuka p X S 1)
    (h : Disjoint (Set.range (graph A.rotationPole)) (Set.range (graph A.zero))) :
    IsLineBundle A.rotationModule :=
  (isVectorBundle_one_iff _).mp (partialFrobeniusModification p X S 1 Nat.one_pos A h)

example {r : ℕ} (hr : 0 < r) (A : Shtuka p X S r) (P : A.PullbackConditions)
    (h : Disjoint (Set.range (graph A.rotationPole)) (Set.range (graph A.zero))) :
    ∃ B : Shtuka p X S r, B.E = A.E' ∧ B.E' = A.rotationModule ∧
      B.pole = A.rotationPole ∧ B.zero = A.zero := by
  have H := A.rotationConditionsOfBundle (partialFrobeniusModification p X S r hr A h) P
  exact ⟨A.rotate H, rfl, rfl, rfl, rfl⟩
