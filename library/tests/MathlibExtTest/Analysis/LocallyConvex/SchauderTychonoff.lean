/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.LocallyConvex.SchauderTychonoff

/-! # Tests for the Schauder–Tychonoff theorem -/

open Set MathlibExt.Analysis.SchauderTychonoff

-- The real-indexed cube has its product topology, not the topology of uniform convergence.
-- In particular, the self-map is defined only on the cube and need not be affine.
private abbrev cube : Set (ℝ → ℝ) := univ.pi fun _ ↦ Icc 0 1

example (f : cube → cube) (hf : Continuous f) : ∃ x : cube, f x = x := by
  have : CompactSpace cube := isCompact_iff_compactSpace.mp
    (isCompact_univ_pi fun _ : ℝ ↦ (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  exact exists_fixedPoint ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    (convex_pi fun _ _ ↦ convex_Icc (𝕜 := ℝ) 0 1) f hf

-- Compactness and convexity alone do not exclude the empty domain.
example : IsCompact (∅ : Set ℝ) ∧ Convex ℝ (∅ : Set ℝ) ∧
    Continuous (id : (∅ : Set ℝ) → (∅ : Set ℝ)) ∧ ¬ ∃ x : (∅ : Set ℝ), id x = x := by
  exact ⟨isCompact_empty, convex_empty, continuous_id, fun ⟨x, _⟩ ↦ x.property⟩
