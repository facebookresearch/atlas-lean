/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Measurement.NoisyJudgeCorrection
import Mathlib.Tactic

/-!
# Tests for correcting a noisy judge

* With $T = 9/10$, $F = 1/5$ and $\theta = 1/2$, the corrected estimate has a larger mean squared
  error than the accepted share for $103$ answers and a smaller one for $104$ answers.
* With $T = 3/4$, $F = 1/4$ and $\theta = 1/2$, where the accepted share is unbiased, the corrected
  estimate has a larger mean squared error for every number $m \ge 1$ of answers.

The examples assume counts of accepted answers with the binomial laws of the statements, and the
second one $m \ge 1$; every other hypothesis is proved.
-/

namespace MathlibExtTest.NoisyJudgeCorrection

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.Measurement.NoisyJudgeCorrection
open scoped unitInterval

-- The accuracy 11/20 of the accepted share for T = 9/10, F = 1/5 and θ = 1/2.
private noncomputable def a₀ : I := ⟨11 / 20, by norm_num, by norm_num⟩

private theorem a₀_eq : (a₀ : ℝ) = 1 / 5 + (9 / 10 - 1 / 5) * (1 / 2) := by
  simp only [a₀]; norm_num

/-- With $T = 9/10$, $F = 1/5$ and $\theta = 1/2$, the corrected estimate has a larger mean squared
error than the accepted share for $103$ answers and a smaller one for $104$ answers. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A B : Ω → ℝ}
    (hA : HasLaw A Bin(ℝ, 103, a₀) P) (hB : HasLaw B Bin(ℝ, 104, a₀) P) :
    P[fun ω ↦ (A ω / (103 : ℕ) - 1 / 2) ^ 2] <
        P[fun ω ↦ ((A ω / (103 : ℕ) - 1 / 5) / (9 / 10 - 1 / 5) - 1 / 2) ^ 2] ∧
      P[fun ω ↦ ((B ω / (104 : ℕ) - 1 / 5) / (9 / 10 - 1 / 5) - 1 / 2) ^ 2] <
        P[fun ω ↦ (B ω / (104 : ℕ) - 1 / 2) ^ 2] := by
  have hTF : (9 / 10 : ℝ) ≠ 1 / 5 := by norm_num
  obtain ⟨h1, h2⟩ := corrected_worse_iff (by norm_num) hA hTF a₀_eq
  obtain ⟨h3, h4⟩ := corrected_worse_iff (by norm_num) hB hTF a₀_eq
  have ha : (a₀ : ℝ) = 11 / 20 := by simp only [a₀]
  refine ⟨h1.mpr (by rw [ha]; norm_num), ?_⟩
  rcases lt_trichotomy (P[fun ω ↦ (B ω / (104 : ℕ) - 1 / 2) ^ 2])
    (P[fun ω ↦ ((B ω / (104 : ℕ) - 1 / 5) / (9 / 10 - 1 / 5) - 1 / 2) ^ 2]) with h | h | h
  · have := h3.mp h; rw [ha] at this; norm_num at this
  · have := h4.mp h; rw [ha] at this; norm_num at this
  · exact h

/-- With $T = 3/4$, $F = 1/4$ and $\theta = 1/2$, where the accepted share is unbiased, the
corrected estimate has a larger mean squared error for every number $m \ge 1$ of answers. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hA : HasLaw A Bin(ℝ, m, ⟨1 / 2, by norm_num, by norm_num⟩) P) :
    P[fun ω ↦ (A ω / m - 1 / 2) ^ 2] <
      P[fun ω ↦ ((A ω / m - 1 / 4) / (3 / 4 - 1 / 4) - 1 / 2) ^ 2] := by
  refine (corrected_worse_iff hm hA (by norm_num) (by norm_num)).1.mpr ?_
  norm_num

end MathlibExtTest.NoisyJudgeCorrection
