/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.Presheaf.MultilinearStalk

/-!
# Descending the germ maps

The germ maps themselves form a compatible family and give the
identity on the stalk.
-/

open CategoryTheory TopologicalSpace TopCat.Presheaf

universe u

example {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (x : X) :
    ∃ t : ↑(stalk M.presheaf x) →ₗ[R.stalk x] ↑(stalk M.presheaf x),
      t = LinearMap.id ∧ ∀ (U : Opens X) (h : x ∈ U) a,
        t (M.germₛₗ x U h a) = M.germₛₗ x U h a := by
  obtain ⟨t, ht⟩ := M.exists_linear_germ x (M.germₛₗ x)
    (fun f h a => germ_res_apply M.presheaf f x h a)
  refine ⟨t, LinearMap.ext fun m => ?_, ht⟩
  obtain ⟨U, h, a, rfl⟩ := exists_germ_eq M.presheaf m
  exact ht U h a
