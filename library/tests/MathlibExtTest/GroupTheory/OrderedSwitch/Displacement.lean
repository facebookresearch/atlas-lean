/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderedSwitch.Displacement

open OrderedSwitch

/-- A normal subgroup containing an element that moves the origin contains every switch. -/
example (N : Subgroup switches) [N.Normal] (g : switches) (hg : g ∈ N)
    (h : g.val 0 ≠ 0) : N = ⊤ := by
  have := switches_simple
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with e | e
  · rw [e, Subgroup.mem_bot] at hg
    exact (h (by rw [hg]; rfl)).elim
  · exact e
