/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualClosedBoundaryBounded
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomology bounds for objects in the boundary image
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.BorderedIndDerivedModels

attribute [local instance] sourceAbelianPreadditive

attribute [local instance] HasDerivedCategory.standard

example (k : Type) [Field k] (B : BorderedSpace)
    [B.HasLocallyCompactAmbient]
    [CompactSheafSource k (boundarySpace B)] [CompactSheafSource k B.ambient]
    (P : CompactPushforwardSource k (boundaryInclusion B))
    (D : IndPushforwardSource k (boundaryInclusion B) P)
    [(indProperImage k (boundaryInclusion B) P D).Additive]
    (H : DerivedIndPushforwardSource k (boundaryInclusion B) P D)
    (K : IndDerived k B.ambient) (hK : boundaryImage k B P D H K) :
    ∃ a b : ℤ, K.IsGE a ∧ K.IsLE b := by
  obtain ⟨F, ⟨e⟩⟩ := hK
  obtain ⟨a, b, h⟩ := actual_closed_boundary_bounded k B P D H F
  refine ⟨a, b, (DerivedCategory.isGE_iff K a).2 fun i hi => ?_,
    (DerivedCategory.isLE_iff K b).2 fun i hi => ?_⟩
  · exact (h i (.inl hi)).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)
  · exact (h i (.inr hi)).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)

end WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests
