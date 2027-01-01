/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.SelfIntersectionFormal

/-!
# The resulting isomorphism of derived objects

Check that the criterion supplies an isomorphism to the complex
of the actual cohomology sheaves with zero differential.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
open WantedExt.AlgebraicGeometry.DerivedSelfIntersectionsWanted

attribute [local instance] HasDerivedCategory.standard

universe u

example
    [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}]
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (X Y : Over (Spec (.of k))) [Smooth X.hom] [Smooth Y.hom]
    [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom] [IsSeparated Y.hom]
    (i : X ⟶ Y) [IsClosedImmersion i.left] (N : ConormalExtension i.left) :
    Nonempty (selfIntersection i.left ≅
      DerivedCategory.Q.obj (formalCohomologyComplex (selfIntersection i.left))) :=
  self_intersection_formal k X Y i N
