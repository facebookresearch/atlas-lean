/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Step

/-! The distinguished element itself always belongs to the covered set. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] [Countable G] (t : G) : CanCover ⊥ t t := by
  refine ⟨G, _, inferInstance, MonoidHom.id _, ⊥, inferInstance, Function.injective_id,
    le_of_eq (Subgroup.map_id _), ?_, ?_, .inr rfl⟩
  · intro _ _ _ h ne
    exact (ne (Subgroup.mem_bot.mp h)).elim
  · exact fun _ h _ => Subgroup.mem_bot.mp h
