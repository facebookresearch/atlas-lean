/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.WaveEquation.StationarySound

/-!
# Tests for stationary sound

## i. Overview

These examples apply the pointwise classification at rest, at sonic speed and above it.

## ii. Key results

At rest only the zero covector gives zero. At sonic speed strict positivity is equivalent
to lying off the flow line. Above sonic speed the four-dimensional test gives three
positive transverse directions and a negative longitudinal direction.

## iii. Table of contents

- A. Three flow regimes

## iv. References

- `PhyslibExt.ClassicalMechanics.WaveEquation.stationary_sound_type`
-/

open PhyslibExt.ClassicalMechanics.WaveEquation
open Module
open scoped InnerProductSpace

/-! ## A. Three flow regimes -/

example (ξ : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) :
    c ^ 2 * ‖ξ‖ ^ 2 - ⟪(0 : EuclideanSpace ℝ (Fin 2)), ξ⟫_ℝ ^ 2 = 0 ↔ ξ = 0 := by
  have h := (stationary_sound_type (n := 2) (by decide) 0 hc).1 (by simpa using hc)
  constructor
  · intro he
    by_contra hξ
    exact (h ξ hξ).ne' he
  · rintro rfl
    simp

example (v ξ : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    0 < ‖v‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪v, ξ⟫_ℝ ^ 2 ↔ ξ ∉ ℝ ∙ v := by
  have h := (stationary_sound_type (by decide) v (norm_pos_iff.mpr hv)).2.1 rfl
  exact ⟨fun hpos hmem => hpos.ne' ((h.2.2 ξ).mpr hmem),
    fun hξ => lt_of_le_of_ne (h.2.1 ξ) (Ne.symm (mt (h.2.2 ξ).mp hξ))⟩

example (v : EuclideanSpace ℝ (Fin 4)) (hv : 1 < ‖v‖) :
    ‖v‖ ^ 2 - ⟪v, v⟫_ℝ ^ 2 < 0 ∧ finrank ℝ (ℝ ∙ v)ᗮ = 3 ∧
      ∀ y ∈ (ℝ ∙ v)ᗮ, y ≠ 0 → 0 < ‖y‖ ^ 2 - ⟪v, y⟫_ℝ ^ 2 := by
  obtain ⟨_, _, hdim, _, hneg, hpos⟩ :=
    (stationary_sound_type (by decide) v (c := 1) zero_lt_one).2.2.1 hv
  have hv0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  refine ⟨?_, hdim, ?_⟩
  · simpa only [one_pow, one_mul] using hneg v (Submodule.mem_span_singleton_self v) hv0
  · simpa only [one_pow, one_mul] using hpos
