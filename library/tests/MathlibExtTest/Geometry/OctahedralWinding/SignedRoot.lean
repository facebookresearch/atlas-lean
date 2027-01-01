/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.SignedRoot
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open scoped ContDiff

example (d : Coord 3 → ℝ) (hd : ContDiff ℝ ∞ d) (hn : ∀ x, d x ≠ 0) :
    ∃ t : Coord 3 → ℝ, ContDiff ℝ ∞ t ∧ (∀ x, t x ^ 2 = 1) ∧
      ∀ x, ∃ a : Coord 3 → ℝ, a x ≠ 0 ∧ t x = a x * d x := by
  obtain ⟨t, ht, h, h'⟩ := signed_root isOpen_univ isClosed_empty (empty_subset _)
    (fun _ _ => hd.contDiffAt) (b := fun _ => 0) contDiff_const
    (fun x _ hx => (hn x hx).elim) (by simp)
  refine ⟨t, ht, fun x => h' x (by simp), ?_⟩
  intro x
  obtain ⟨a, _, ha, he⟩ := h x trivial
  exact ⟨a, ha, he.eq_of_nhds⟩
