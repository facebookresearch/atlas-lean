/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentMomentCover

open Metric MeasureTheory Real
open MathlibExt.Analysis.UnivalentClassSShared

example {f g : ℂ → ℂ} (hf : IsNormalizedUnivalent f)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * Complex.exp (g z)) :
    ∃ K : ℝ, ∀ R L : ℝ, 1 / 2 ≤ R → R < 1 → 1 ≤ L → -log (1 - R) ≤ L →
      ∃ d : ℂ → ℝ, IntegrableOn d (closedBall 0 (R ^ 2)) ∧
        (∫ z in closedBall (0 : ℂ) (R ^ 2), d z) ≤ K * L ^ 3 := by
  obtain ⟨K, _, _, h⟩ := Complex.exists_moment_density hf hg h0 he
  refine ⟨K, fun R L hr hr1 hl hl' => ?_⟩
  obtain ⟨d, hi, _, hb, _⟩ := (h R L hr hr1 hl hl').2.2 0
  exact ⟨d, hi, by simpa using hb⟩
