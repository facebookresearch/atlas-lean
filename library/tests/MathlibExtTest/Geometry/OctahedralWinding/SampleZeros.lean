/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.SampleZeros
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

example {K : ℝ} {φ : Coord 3 → ℝ} {T : Coord 3 → Coord 3} {p q : Coord 3}
    (H : Poles φ (components φ) T p q) (hK : 0 < K)
    (hl : ∀ x, -(1 / 2) ≤ φ x) (hf : ∀ x, K ≤ ‖x‖ → 1 ≤ φ x) :
    ∃ x y : Coord 3, x ≠ y ∧ φ x = 0 ∧ φ y = 0 := by
  obtain ⟨x, r, e, hr, he, h⟩ := sample_zeros H hK hl hf
  refine ⟨_, _, ?_, h 0⟩
  intro h'
  have hh : (2 * r) • e 0 = 0 := by
    rw [show (2 * r) • e 0 = (x + r • e 0) - (x - r • e 0) by module, h', sub_self]
  have h0 := (smul_eq_zero.mp hh).resolve_left (by positivity)
  have hu := he 0 0
  simp [h0] at hu
