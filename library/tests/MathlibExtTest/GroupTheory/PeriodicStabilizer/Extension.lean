/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Extension

/-! Starting with the trivial subgroup requires no hypotheses on conjugation. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] [Countable G] {t : G} (inv : t⁻¹ = t) (ne : t ≠ 1)
    (w : G) : CanCover ⊥ t w := by
  apply extend _ _ inv (fun h => ne (Subgroup.mem_bot.mp h))
  · intro _ _ _ h n
    exact (n (Subgroup.mem_bot.mp h)).elim
  · exact fun _ h _ => Subgroup.mem_bot.mp h
