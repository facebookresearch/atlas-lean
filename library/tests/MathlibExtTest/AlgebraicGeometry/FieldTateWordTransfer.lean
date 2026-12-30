/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldTateWordTransfer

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

example {X : Scheme.{0}} (U : X.Etale) [Subsingleton U.left]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ X)
    (t : GeometricLift p U) (ζ : Ωˣ) (hu : IsUnit (l : Ω)) (hζ : IsPrimitiveRoot ζ l) :
    ∃ w : (S.coefficient X 0).obj.obj (op U), ∀ a, ∃ n : ℕ, a = n • w := by
  obtain ⟨w, hw⟩ := fieldTateWord S P 0 U 1 (one_pow _)
  refine ⟨w, fun a => fieldTateMultiple S P 0 U p t ζ hu hζ w a ?_⟩
  rw [hw Ω p t ζ hu hζ 0 (by rw [zpow_zero]; exact map_one _), pow_zero]
  rfl
