/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.SprtExpectedSampleSize

/-!
# Tests for the SPRT sample-size identities
-/

open MeasureTheory InformationTheory
open scoped ENNReal

-- On binary data take the two possible increments as boundaries. The very first sample
-- decides the test, and the two error-weighted ratios must both give one.
example {P₀ P₁ : Measure Bool} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hne : P₀ ≠ P₁) (h₁₀ : P₁ ≪ P₀) (h₀₁ : P₀ ≪ P₁)
    (ha : llr P₁ P₀ true < 0) (hb : 0 < llr P₁ P₀ false) :
    let a := llr P₁ P₀ true
    let b := llr P₁ P₀ false
    let α := (Measure.infinitePi fun _ : ℕ => P₀).real (sprtAcceptOne P₀ P₁ h₁₀ h₀₁ a b)
    let β := (Measure.infinitePi fun _ : ℕ => P₁).real (sprtAcceptZero P₀ P₁ h₁₀ h₀₁ a b)
    1 = ((1 - β) * b + β * a) / (klDiv P₁ P₀).toReal ∧
    1 = (-(1 - α) * a - α * b) / (klDiv P₀ P₁).toReal := by
  intro a b α β
  let N := sprtTime P₀ P₁ h₁₀ h₀₁ a b
  let L := llrSum P₀ P₁ h₁₀ h₀₁
  have hfirst (ω : ℕ → Bool) : L 1 ω = a ∨ L 1 ω = b := by
    cases h : ω 0 <;> simp [L, llrSum, h, a, b]
  have hN (ω : ℕ → Bool) : N ω = ((1 : ℕ) : WithTop ℕ) := by
    refine le_antisymm (hittingAfter_le_of_mem le_rfl ?_) (le_hittingAfter ω)
    exact (hfirst ω).imp (fun h => h.le) (fun h => h.ge)
  have hmean (P : Measure Bool) [IsProbabilityMeasure P] :
      (∫⁻ ω, ((show ℕ∞ from N ω) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P)) = 1 := by
    have hone (ω) : ((show ℕ∞ from N ω) : ℝ≥0∞) = 1 := by
      rw [hN]
      exact (ENat.toENNReal_coe 1).trans Nat.cast_one
    simp [hone]
  have hhit (ω : ℕ → Bool) : stoppedValue L N ω = a ∨ stoppedValue L N ω = b := by
    rw [stoppedValue, hN]
    exact hfirst ω
  have h := sprt_expectedSampleSize_klDiv hne h₁₀ h₀₁ Integrable.of_finite Integrable.of_finite
    ha hb ((hmean P₁).trans_ne ENNReal.one_ne_top) ((hmean P₀).trans_ne ENNReal.one_ne_top)
  have hz := h.2.2.2.2.2.2 (ae_of_all _ hhit) (ae_of_all _ hhit)
  rw [hmean P₁, hmean P₀, ENNReal.toReal_one] at hz
  exact hz
