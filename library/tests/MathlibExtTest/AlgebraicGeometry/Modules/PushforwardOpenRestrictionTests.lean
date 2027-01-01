/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.AlgebraicGeometry.Modules.PushforwardOpenRestriction

/-!
# Examples for the open restriction of a direct image

The examples compose the section transport with its inverse and use naturality for an arbitrary
module morphism.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
universe u

namespace MathlibExtTest.AlgebraicGeometry.Modules.PushforwardOpenRestrictionTests

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

/-- Transport along the equality of opens commutes with a module morphism on every section. -/
example {M N : X.Modules} (φ : M ⟶ N) (D : U.toScheme.Opens)
    (s : ((pushforward f ⋙ restrictFunctor U.ι).obj M).val.obj (op D)) :
    ((pushforwardOpenRestrictionIso f U).hom.app N).app D
      (((pushforward f ⋙ restrictFunctor U.ι).map φ).app D s) =
      ((restrictFunctor (f ⁻¹ᵁ U).ι ⋙ pushforward (f ∣_ U)).map φ).app D
        (((pushforwardOpenRestrictionIso f U).hom.app M).app D s) := by
  have h := (pushforwardOpenRestrictionIso f U).hom.naturality φ
  have hD := congrArg (fun ψ => ψ.app D) h
  exact ConcreteCategory.congr_hom hD s

/-- The forward transport followed by the inverse comparison gives back the section. -/
example (M : X.Modules) (D : U.toScheme.Opens)
    (s : ((pushforward f ⋙ restrictFunctor U.ι).obj M).val.obj (op D)) :
    ((pushforwardOpenRestrictionIso f U).inv.app M).app D
      (M.presheaf.map (eqToHom (image_morphismRestrict_preimage f U D)).op s) = s := by
  let e := (pushforwardOpenRestrictionIso f U).app M
  have h := congrArg (fun t => e.inv.app D t)
    (pushforwardOpenRestrictionIso_hom_app_apply f U M D s).symm
  have hD := congrArg (fun ψ => ψ.app D) e.hom_inv_id
  exact h.trans (ConcreteCategory.congr_hom hD s)

/-- The reverse transport followed by the forward comparison gives back the section. -/
example (M : X.Modules) (D : U.toScheme.Opens)
    (s : ((restrictFunctor (f ⁻¹ᵁ U).ι ⋙ pushforward (f ∣_ U)).obj M).val.obj (op D)) :
    ((pushforwardOpenRestrictionIso f U).hom.app M).app D
      (M.presheaf.map (eqToHom (image_morphismRestrict_preimage f U D).symm).op s) = s := by
  let e := (pushforwardOpenRestrictionIso f U).app M
  have h := congrArg (fun t => e.hom.app D t)
    (pushforwardOpenRestrictionIso_inv_app_apply f U M D s).symm
  have hD := congrArg (fun ψ => ψ.app D) e.inv_hom_id
  exact h.trans (ConcreteCategory.congr_hom hD s)

end MathlibExtTest.AlgebraicGeometry.Modules.PushforwardOpenRestrictionTests
