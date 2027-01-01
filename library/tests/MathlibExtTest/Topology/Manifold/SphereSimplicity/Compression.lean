/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Compression

import Mathlib.Topology.Algebra.Group.Basic

/-! # Compress a translation, checking the center and the boundary -/

open MathlibExt.Topology.Manifold.SphereSimplicity

example : ∃ g : ℝ ≃ₜ ℝ, g 0 = 1 ∧ g 2 = 2 ∧ g (-3) = -3 := by
  have h (x : ℝ) : dist (Homeomorph.addLeft 1 x) x ≤ 1 := by
    simp
  obtain ⟨g, hg, he⟩ := compression (by grind : (0 : ℝ) < 1) _ h
  refine ⟨g, ?_, he _ (by simp), he _ (by simp; grind)⟩
  have h₀ := hg 0
  rw [compress_eq (by grind) (by simp), compress_eq (by grind) (by simp)] at h₀
  simpa using h₀
