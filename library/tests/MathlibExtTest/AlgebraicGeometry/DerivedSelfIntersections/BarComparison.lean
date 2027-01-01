/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.BarComparison

/-!
# Bar comparison for the direct image itself

For a closed immersion into a scheme over a field, assuming the derived
functors exist, test the bar comparison on the direct image of the unit.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

universe u

example [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}]
    {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    (i : X ⟶ Y) [IsClosedImmersion i] :
    Nonempty (selfIntersection i ≅ (pullbackSource i).obj (barComplex p (directUnit i))) :=
  ⟨selfIntersectionIsoBar p i _ (𝟙 (directUnit i))⟩
