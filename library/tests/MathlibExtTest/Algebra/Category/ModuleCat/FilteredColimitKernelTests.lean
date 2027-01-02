/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.FilteredColimitKernel

/-!
# Tests for kernels of filtered module-colimit maps
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

#check @ModuleCat.colimMap_apply_eq_zero_iff_of_app
#print axioms ModuleCat.colimMap_apply_eq_zero_iff_of_app


open CategoryTheory CategoryTheory.Limits

universe u

example {R J : Type u} [Ring R] [SmallCategory J] [IsFiltered J]
    {F A B : J ⥤ ModuleCat.{u} R}
    (η : F ⟶ A) (θ : F ⟶ B)
    (hker : ∀ j (x : F.obj j), η.app j x = 0 ↔ θ.app j x = 0) :
    LinearMap.ker (colimMap η).hom = LinearMap.ker (colimMap θ).hom := by
  ext x
  change colimMap η x = 0 ↔ colimMap θ x = 0
  exact ModuleCat.colimMap_apply_eq_zero_iff_of_app η θ hker x
