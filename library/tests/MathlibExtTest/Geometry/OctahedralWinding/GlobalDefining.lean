/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.GlobalDefining
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open scoped ContDiff

example {S U : Set (Coord 3)} {d : Coord 3 → ℝ}
    (hs : IsCompact S) (ho : IsOpen U) (hu : S ⊆ U)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ d x) (hz : ∀ x ∈ U, d x = 0 ↔ x ∈ S)
    (hn : ∀ x ∈ S, fderiv ℝ d x ≠ 0) :
    ∃ φ : Coord 3 → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0 := by
  obtain ⟨φ, _, _, hφ, _, _, he, h, _⟩ := global_defining hs ho hu hd hz
    (V := fun _ => 0) (fun _ _ => contDiffAt_const)
  refine ⟨φ, hφ, fun x hx => ?_⟩
  obtain ⟨c, hc, h'⟩ := h x ((he x).mp hx)
  rw [h']
  exact smul_ne_zero hc (hn x ((he x).mp hx))
