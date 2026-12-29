/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.CappedArc.Barrier

open Set Filter Topology MathlibExt.Topology.Knot.CappedArc

example (P : ℝ × ℝ → Prop)
    (loc : ∀ p ∈ Icc ((-2, 1) : ℝ × ℝ) (2, 3), ∀ᶠ q in 𝓝 p, P q ↔ P p)
    (bot : ∀ x ∈ Icc (-2 : ℝ) 2, P (x, 1)) :
    ∃ x ∈ Icc (-2 : ℝ) 2, P (x, 3) := by
  obtain ⟨⟨x, y⟩, h, _, e, hp⟩ := rectangle_barrier (l := -2) (r := 2) (a := 1) (b := 3)
    (by norm_num) (by norm_num) isCompact_empty
    (by simp) (by simp) (by simp) P
    (fun p hp _ => (loc p hp).filter_mono nhdsWithin_le_nhds)
    (fun ⟨x, y⟩ h _ e => by
      change y = 1 at e
      subst y
      exact bot x ⟨h.1.1, h.2.1⟩)
  change y = 3 at e
  subst y
  exact ⟨x, ⟨h.1.1, h.2.1⟩, hp⟩
