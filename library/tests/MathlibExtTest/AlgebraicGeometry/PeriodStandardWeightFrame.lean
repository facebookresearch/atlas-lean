/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PeriodStandardWeightFrame

namespace WantedExt.AlgebraicGeometry.PeriodGroupPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G]

open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open MathlibExt.LinearAlgebra.LocalizedLattices

example {n : ℕ} (ρ : Representation E.field G n) (μ : Cocharacter E.field G)
    (W : WeightSplitting E.field G n ρ μ) (i : Fin n) :
    ((weightFrame p C T L x G n ρ μ W).basis i).val =
      standardMap (DeRhamPlus p T.affine.pair) x.value n (fun j ↦ L.map (W.basis j i)) :=
  funext ((weightFrame p C T L x G n ρ μ W).columns i)

example (ρ : Representation E.field G 0) (μ : Cocharacter E.field G)
    (W : WeightSplitting E.field G 0 ρ μ) :
    IsBoundedBy (DeRhamPlus p T.affine.pair) x.value 0
      (weightFrame p C T L x G 0 ρ μ W).lattice 0 := by
  simp [IsBoundedBy, (weightFrame p C T L x G 0 ρ μ W).normalized]

end WantedExt.AlgebraicGeometry.PeriodGroupPositions
