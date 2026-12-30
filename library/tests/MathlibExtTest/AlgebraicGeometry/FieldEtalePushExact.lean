/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldEtalePushExact

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction

variable (k L : Type) [Field k] [Field L] [Algebra k L] [Module.Finite k L]
  [(baseChange (Spec.algebraMap k L)).IsContinuous (Spec (.of k)).smallEtaleTopology
    (Spec (.of L)).smallEtaleTopology]

example {F G : Coefficients (Spec (.of L))} (g : F ⟶ G) [Epi g] :
    Epi ((pushforward (Spec.algebraMap k L)).map g) := by
  have := fieldPushPreservesEpis k L
  infer_instance

example [HasDerivedPushforward (Spec.algebraMap k L)]
    (B : Coefficients (Spec (.of L))) :
    IsIso ((pushUnit (Spec.algebraMap k L)).app
      ((CochainComplex.singleFunctor (Coefficients (Spec (.of L))) 0).obj B)) := by
  have := fieldPushUnitIso k L
  infer_instance
