/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryRelativeEntropy

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval
open MathlibExt.InformationTheory

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropy

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private lemma half_ne_one : half ≠ 1 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 1) (congrArg Subtype.val h)
private lemma half_ne_zero : half ≠ 0 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)

/-- Reversing the Bernoulli laws changes the cost from `log 2` to infinity. -/
example : binaryRelativeEntropy 1 half = ENNReal.ofReal (Real.log 2) ∧
    binaryRelativeEntropy half 1 = ∞ := by
  constructor
  · rw [binaryRelativeEntropy_eq_ofReal 1 half (fun h => (half_ne_zero h).elim) (fun _ => rfl)]
    norm_num [half]
  · exact (binaryRelativeEntropy_eq_top_iff _ _).mpr (.inr ⟨rfl, half_ne_one⟩)

/-- At a support mismatch the exponential is one at scale zero, infinite at scale one. -/
example : EReal.exp (↑((0 : ℝ≥0∞) * binaryRelativeEntropy 1 0) : EReal) = 1 ∧
    EReal.exp (↑((1 : ℝ≥0∞) * binaryRelativeEntropy 1 0) : EReal) = ∞ := by
  rw [(binaryRelativeEntropy_eq_top_iff 1 0).mpr (.inl ⟨rfl, one_ne_zero⟩)]
  simp

/-- Midpoint convexity for the exponential, mixing the two opposite point masses. -/
example (p : unitInterval) :
    EReal.exp (binaryRelativeEntropy half p : EReal) ≤
      ENNReal.ofReal (1 / 2) * EReal.exp (binaryRelativeEntropy 0 p : EReal) +
      ENNReal.ofReal (1 / 2) * EReal.exp (binaryRelativeEntropy 1 p : EReal) := by
  have h := exp_binaryRelativeEntropy_convexComb_le 0 1 p half 1
  have wa : (unitInterval.toNNReal (unitInterval.symm half) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    norm_num [half]
  have wb : (unitInterval.toNNReal half : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  simpa only [Icc.convexComb_zero_one, ENNReal.coe_one, one_mul, wa, wb] using h

end MathlibExtTest.InformationTheory.BinaryRelativeEntropy
