/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.PeriodGroupPositionsRepresentedLattice
import Batteries.Tactic.Lint

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AlgebraicGroupPointRepresentations LocalWittCoefficientFields RelativeFarguesFontaineRings
open MarkedUntiltingPeriodModels PeriodGroupPositionModels AffinoidPeriodRings
open MathlibExt.LinearAlgebra.LocalizedLattices
open WantedExt.AlgebraicGeometry.PeriodGroupPositions (representedLattice)

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G] (n : ℕ) (ρ : Representation E.field G n)

-- A vector belongs precisely when it is the matrix image of an integral vector.
example (g : GenericGroup p C T L x G) (v : Ambient (DeRhamPlus p T.affine.pair) x.value n) :
    v ∈ (representedLattice p C T L x G n ρ g).lattice.module ↔
      ∃ z : Fin n → DeRhamPlus p T.affine.pair,
        (representationMatrix p C T L x G ρ g).val.mulVec
          (standardMap _ x.value n z) = v := by
  rw [(representedLattice p C T L x G n ρ g).normalized]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

-- The identity point fixes the standard lattice, including in dimension zero.
example : (representedLattice p C T L x G n ρ 1).lattice.module =
    standard (DeRhamPlus p T.affine.pair) x.value n := by
  rw [(representedLattice p C T L x G n ρ 1).normalized]
  have h : representationMatrix p C T L x G ρ 1 = 1 := map_one _
  simp [representedModule, h]

#print axioms WantedExt.AlgebraicGeometry.PeriodGroupPositions.representedLattice
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.PeriodGroupPositionsRepresentedLattice
