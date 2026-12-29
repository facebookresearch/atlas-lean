/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

attribute [local instance] sourceAbelianPreadditive HasDerivedCategory.standard

example (k : Type) [Field k] (X Y : TopCat.{0})
    [CompactSheafSource k X] [CompactSheafSource k Y]
    (f : X ⟶ Y) (P : CompactPushforwardSource k f) (D : IndPushforwardSource k f P)
    [(indProperImage k f P D).Additive] :
    ∃ η : pushforwardBeforeDeriving k f P D ⟶ DerivedCategory.Q ⋙
        derivedIndProperImage k f P D (actual_derived_ind_proper_image_source k X Y f P D),
      Functor.IsRightDerivedFunctor
        (derivedIndProperImage k f P D (actual_derived_ind_proper_image_source k X Y f P D))
        η (HomologicalComplex.quasiIso (IndSheaf k X) (.up ℤ)) := by
  have := (actual_derived_ind_proper_image_source k X Y f P D).hasDerived
  refine ⟨(pushforwardBeforeDeriving k f P D).totalRightDerivedUnit DerivedCategory.Q
    (HomologicalComplex.quasiIso (IndSheaf k X) (.up ℤ)), ?_⟩
  unfold derivedIndProperImage
  infer_instance
