/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeBetaInverseCompatibility
public import MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal.Presheaf
public import MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal.Sheafification

/-!
# Ordinary inverse image preserves the sheaf tensor

Let `f : Y ⟶ X` be a continuous map. Suppose both spaces have sheafification of complex
module presheaves and carry `CompactSheafSource` and `IndSpaceSource` contexts over `ℂ`.
Then ordinary inverse image along `f` is braided monoidal for their sheafified tensors.

## References

* [M. Kashiwara and P. Schapira, *Sheaves on Manifolds*
  (§2.3)][kashiwaraSchapira1990sheaves] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProjectiveProductSourceRequests

open _root_.CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry
open CompactSupportIndSheaves NativeIndDifferentialContexts NativeBetaInverseCompatibility
open OrdinaryInverseMonoidal

/-- The ordinary inverse image of sheaves of complex vector spaces is braided monoidal for the
sheafified tensor products. -/
@[instance_reducible, nolint defsWithUnderscore]
public def actual_ordinary_inverse_monoidal {X Y : TopCat.{0}} (f : Y ⟶ X)
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
    [HasSheafify (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)]
    [CompactSheafSource ℂ X] [CompactSheafSource ℂ Y] [IndSpaceSource X] [IndSpaceSource Y] :
  OrdinaryInverseMonoidalSource f := by
  let A := ModuleCat.{0} ℂ
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology Y
  let L := presheafToSheaf J A
  let P := (Opens.map f).op.lan (H := A)
  let S := presheafToSheaf K A
  let F := TopCat.Sheaf.pullback A f
  letI sourceBraided : L.Braided := sheafificationBraided X
  letI targetBraided : S.Braided := sheafificationBraided Y
  letI inverseBraided : P.Braided := presheafPullbackBraided ℂ f
  let left := (sheafificationAdjunction J A).comp (TopCat.Sheaf.pullbackPushforwardAdjunction A f)
  let right := ((Opens.map f).op.lanAdjunction A).comp (sheafificationAdjunction K A)
  letI lifting : Localization.Lifting L J.W (P ⋙ S) F := ⟨left.leftAdjointUniq right⟩
  exact { braided := braidedLocalization L J.W F (P ⋙ S) }

end WantedExt.AlgebraicGeometry.ProjectiveProductSourceRequests
