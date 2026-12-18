/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.BallMultiplier

/-!
# Tests for Fefferman's ball multiplier theorem

A proposed finite bound fails already on a Schwartz function. Check this formulation at the
endpoint, below two, and above two, including in dimension greater than two.
-/

open MeasureTheory
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.HarmonicAnalysis.BallMultiplierWanted

private theorem exists_counterexample {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp : p ≠ ∞) (hp₂ : p ≠ 2) (C : ℝ≥0∞) (hC : C ≠ ∞) :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume <
        eLpNorm (𝓕⁻ ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
          (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)))) p volume := by
  by_contra! h
  exact not_exists_eLpNorm_ballMultiplier_le hn hp₁ hp hp₂ ⟨C, hC, h⟩

example := @exists_counterexample 2 (by decide) 1 le_rfl (by norm_num) (by norm_num)
example := @exists_counterexample 2 (by decide) (ENNReal.ofReal (3 / 2))
  (by simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (by norm_num : 1 ≤ (3 : ℝ) / 2))
  ENNReal.ofReal_ne_top
  (by
    apply ne_of_lt
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num)
example := @exists_counterexample 3 (by decide) 4 (by norm_num) (by norm_num) (by norm_num)
