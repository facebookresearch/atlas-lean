/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldLocalTateTrace

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem

variable {l : ℕ} [Fact l.Prime]
variable {sh : AllSheafificationSources} {ct : AllContinuousSources}
  {ds : AllDerivedSectionsSources} {dp : AllDerivedPushSources}
variable (S : Data l) (P : StalkSources S) (j : ℕ)

set_option backward.isDefEq.respectTransparency false in
example {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] (U : X.Etale) :
    TateTraceFormula S P j f U 0 0 := by
  intro B _ _ p t ζ hu hζ
  dsimp only
  unfold stalkSection
  rw [map_zero, map_zero, eq_comm]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_zero, map_zero, map_zero, smul_zero]
