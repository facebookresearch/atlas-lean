/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Distribution.SplitDriftWeakForm
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Tests for the interior weak form of a split drift -/

open MeasureTheory MathlibExt.Analysis.Distribution

namespace MathlibExtTest.Analysis.Distribution.SplitDriftWeakForm

-- The zero field solves the weak form of the homogeneous equation on the whole space, for any
-- constant coefficients.
example (d : ℕ) (a₀ b₀ c₀ : ℝ) :
    IsInteriorWeakFormSplitDrift (d := d) Set.univ (fun _ _ _ ↦ a₀) (fun _ _ ↦ b₀) (fun _ ↦ c₀)
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨isOpen_univ, contDiffOn_const, ⟨fun _ _ ↦ aestronglyMeasurable_const,
    fun _ ↦ aestronglyMeasurable_const, aestronglyMeasurable_const⟩,
    fun _ _ ↦ ⟨Set.univ, Filter.univ_mem, max |a₀| (max |b₀| |c₀|), fun _ _ ↦
      ⟨fun _ _ ↦ le_max_left _ _, fun _ ↦ (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩⟩,
    locallyIntegrableOn_zero, fun φ _ _ _ ↦ ?_⟩
  simp

-- The weak form only holds on an open set.
example {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a b c f u}
    (h : IsInteriorWeakFormSplitDrift Ω a b c f u) : IsOpen Ω :=
  h.1

end MathlibExtTest.Analysis.Distribution.SplitDriftWeakForm
