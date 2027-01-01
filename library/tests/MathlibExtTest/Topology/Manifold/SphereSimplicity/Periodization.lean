/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Periodization

/-! # Agreement at both edges of the central collar -/

open MathlibExt.Topology.Manifold.SphereSimplicity

example (p : Slab ℝ) : ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
    e (3, -1 / 10) = p.f (3, -1 / 10) ∧ e (2, 1 / 10) = p.f (2, 1 / 10) ∧
    dist (e (1, -100)) (1, -100) ≤ 13 := by
  obtain ⟨e, hd, h⟩ := p.periodize
  exact ⟨e, h _ (by change |(-1 : ℝ) / 10| ≤ 1 / 10; grind),
    h _ (by change |(1 : ℝ) / 10| ≤ 1 / 10; grind), hd _⟩
