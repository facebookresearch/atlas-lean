/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Subdirect

/-! Apply the subdirect argument to the pair of projections on root fixers. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example : Model fixers := by
  apply model_of_pair (projection false) (projection true) _ _ pair_injective
  · rw [MonoidHom.range_eq_top.mpr (projection_onto false)]
    exact (embeds_subtype _).model_iff.mpr model_binary
  · rw [MonoidHom.range_eq_top.mpr (projection_onto true)]
    exact .top

example : Model ((MonoidHom.id Γ).prod (MonoidHom.id Γ)).range := by
  apply model_step
  · have := (embeds_id Γ).2
    exact (embeds_subtype _).model_iff.mpr model_binary
  · rw [MonoidHom.range_eq_top.mpr Function.surjective_id]
    exact .top
