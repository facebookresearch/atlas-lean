/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CompactMixedMinimax
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Tests for mixed minimax on the unit interval -/

open MeasureTheory ProbabilityTheory MathlibExt.GameTheory.CompactMixedMinimax
open scoped unitInterval

-- Pure actions embedded as Dirac laws keep the order of the two payoff arguments.
example (A : C(I × I, ℝ)) (x y : I) : expectedGain A (Measure.dirac x).toProbabilityMeasure
    (Measure.dirac y).toProbabilityMeasure = A (x, y) := by
  simp [expectedGain]

private def squareGap : C(I × I, ℝ) :=
  ⟨fun z => ((z.1 : ℝ) - z.2) ^ 2, by fun_prop⟩

-- The squared-distance example is proved here as a test, not attributed to the source theorem.
-- For squared distance, mixing equally between the endpoints guarantees 1/4 to the row player.
-- The column player caps the gain at 1/4 by choosing the midpoint.
example : (⨆ F, ⨅ G, expectedGain squareGap F G) = 1 / 4 ∧
    (⨅ G, ⨆ F, expectedGain squareGap F G) = 1 / 4 := by
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let P := (bernoulliMeasure (0 : I) 1 m).toProbabilityMeasure
  let Q := (Measure.dirac m).toProbabilityMeasure
  have hlo (G : ProbabilityMeasure I) : 1 / 4 ≤ expectedGain squareGap P G := by
    change 1 / 4 ≤ ∫ y, ∫ x, squareGap (x, y) ∂bernoulliMeasure 0 1 m ∂(G : Measure I)
    simp_rw [integral_bernoulliMeasure]
    have hc : Continuous (fun y : I => (m : ℝ) • squareGap (0, y) + (1 - m : ℝ) • squareGap (1, y)) :=
      by fun_prop
    have h := integral_mono (μ := (G : Measure I)) (integrable_const (1 / 4 : ℝ))
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun y => by
        change (1 / 4 : ℝ) ≤ 1 / 2 * (0 - (y : ℝ)) ^ 2 + (1 - 1 / 2) * (1 - (y : ℝ)) ^ 2
        nlinarith [sq_nonneg ((y : ℝ) - 1 / 2)])
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hhi (F : ProbabilityMeasure I) : expectedGain squareGap F Q ≤ 1 / 4 := by
    change (∫ y, ∫ x, squareGap (x, y) ∂(F : Measure I) ∂Measure.dirac m) ≤ 1 / 4
    rw [integral_dirac]
    have hc : Continuous (fun x : I => squareGap (x, m)) := by fun_prop
    have h := integral_mono (μ := (F : Measure I))
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const (1 / 4 : ℝ))
      (fun x => by
        change ((x : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4
        nlinarith [mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)])
    simpa only [integral_const, probReal_univ, one_smul] using h
  obtain ⟨F, G, hr, hc, hmax, hmin, _, _⟩ := exists_mixed_minimax squareGap
  have hval := le_antisymm ((hc Q).trans (hhi F)) ((hlo G).trans (hr P))
  exact ⟨hmax.trans hval, hmin.trans hval⟩
