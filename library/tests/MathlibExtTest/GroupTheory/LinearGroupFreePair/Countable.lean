/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Countable

open MathlibExt.GroupTheory.LinearGroupFreePair

example : ∃ H : Subgroup (FreeGroup ℕ), Countable H ∧
    ∀ w : FreeGroup ℕ, w ≠ 1 → ∃ f : ℕ → H, FreeGroup.lift f w ≠ 1 := by
  apply countable_subgroup
  intro w hw
  refine ⟨FreeGroup.of, ?_⟩
  have h : FreeGroup.lift (@FreeGroup.of ℕ) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ (fun _ ↦ FreeGroup.lift_apply_of)
  rwa [h]
