/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.CompactInverse
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open scoped ContDiff

example (K : Set ℝ) (hK : IsCompact K) :
    ∃ U g, IsOpen U ∧ K ⊆ U ∧ LeftInvOn g (id : ℝ → ℝ) U ∧
      ∀ x ∈ U, ContDiffAt ℝ ∞ g x := by
  have h (x : ℝ) : (fderiv ℝ id x).IsInvertible := by
    rw [fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  obtain ⟨U, g, ho, hU, _, _, hi, hs⟩ := compact_inverse hK isOpen_univ
    (subset_univ K) (fun _ _ => contDiffAt_id) (injOn_id _) (fun x _ => h x)
  exact ⟨U, g, ho, hU, hi, hs⟩
