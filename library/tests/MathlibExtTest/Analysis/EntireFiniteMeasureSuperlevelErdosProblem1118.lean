/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.EntireFiniteMeasureSuperlevelErdosProblem1118

/-!
# Tests for finite-measure superlevel sets

The refutation produces a nonconstant entire function with a finite-measure superlevel
set at the threshold and infinite-measure superlevel sets at every smaller level.
-/

open MathlibExt.Analysis.EntireFiniteMeasureSuperlevelErdosProblem1118Wanted MeasureTheory

example : ∃ (f : ℂ → ℂ) (c : ℝ), Differentiable ℂ f ∧ (∃ z w, f z ≠ f w) ∧
    volume {z : ℂ | c < ‖f z‖} < ⊤ ∧
    ∀ t < c, volume {z : ℂ | t < ‖f z‖} = ⊤ := by
  classical
  by_contra h
  apply finiteMeasureSuperlevelLowerable_refuted
  intro f hf hn c hc
  by_contra ht
  exact h ⟨f, c, hf, hn, hc, fun t htc =>
    top_unique (le_of_not_gt fun hfin => ht ⟨t, htc, hfin⟩)⟩
