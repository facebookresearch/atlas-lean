/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BernoulliRelativeEntropy
public import Mathlib.Tactic.NormNum

/-!
# Tests for Bernoulli relative entropy on the reals

Covers the diagonal `p = q`, endpoint matches `p = q = 0` and `p = q = 1`, endpoint mismatches
`q = 0, p = 1/2` and `q = 1, p = 1/2`, and the interior value `D(B(1/2) ‖ B(1/4))`.
-/

noncomputable section

open scoped ENNReal unitInterval MeasureTheory
open _root_.InformationTheory

namespace MathlibExtTest.InformationTheory.BernoulliRelativeEntropy

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

private lemma half_ne_zero : half ≠ 0 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)

private lemma half_ne_one : half ≠ 1 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 1) (congrArg Subtype.val h)

/-- At matching parameters `p = q = 0`, the new equality gives `0` and the laws are AC. -/
example :
    ((klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0) : EReal)) = 0 ∧
    (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0) ≪
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0) := by
  have h := klDiv_bernoulliReal_eq_binaryRelativeEntropy 0 0
  have hspec := (binaryRelativeEntropy_spec 0 0).2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [h.1, hspec]
    norm_num
  · by_contra hnac
    exact (h.2.2.2.mpr hnac).2 rfl

/-- At matching parameters `p = q = 1`, the new equality gives `0` and the laws are AC. -/
example :
    ((klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1) : EReal)) = 0 ∧
    (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1) ≪
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1) := by
  have h := klDiv_bernoulliReal_eq_binaryRelativeEntropy 1 1
  have hspec := (binaryRelativeEntropy_spec 1 1).2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [h.1, hspec]
    norm_num
  · by_contra hnac
    exact (h.2.2.2.mpr hnac).2 rfl

/-- At `q = 0` and `p = 1/2`, the divergence is `∞` and `B(1/2)` is not AC wrt `B(0)`. -/
example :
    klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0) = ∞ ∧
    ¬ (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half) ≪
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0) := by
  have h := klDiv_bernoulliReal_eq_binaryRelativeEntropy half 0
  have hcond : ((0 : unitInterval) = 0 ∨ (0 : unitInterval) = 1) ∧ half ≠ 0 :=
    ⟨.inl rfl, half_ne_zero⟩
  exact ⟨h.2.2.1.mpr hcond, h.2.2.2.mp hcond⟩

/-- At `q = 1` and `p = 1/2`, the divergence is `∞` and `B(1/2)` is not AC wrt `B(1)`. -/
example :
    klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1) = ∞ ∧
    ¬ (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half) ≪
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 1) := by
  have h := klDiv_bernoulliReal_eq_binaryRelativeEntropy half 1
  have hcond : ((1 : unitInterval) = 0 ∨ (1 : unitInterval) = 1) ∧ half ≠ 1 :=
    ⟨.inr rfl, half_ne_one⟩
  exact ⟨h.2.2.1.mpr hcond, h.2.2.2.mp hcond⟩

/-- For `p = 0` and `q = 1/2`, the divergence is finite and equals `log 2` in `EReal`. -/
example :
    ((klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half) : EReal)) =
      (Real.log 2 : EReal) ∧
    (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) 0) ≪
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half) := by
  have h := klDiv_bernoulliReal_eq_binaryRelativeEntropy 0 half
  have hspec := (binaryRelativeEntropy_spec 0 half).2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [h.1, hspec, ite_eq_right half_ne_one]
    congr 1
    norm_num [half]
  · by_contra hnac
    rcases (h.2.2.2.mpr hnac).1 with h0 | h1
    · exact half_ne_zero h0
    · exact half_ne_one h1

/-- For interior points `p = 1/2`, `q = 1/4`, `D(B(1/2) ‖ B(1/4)) ≥ 0` and equals the
two-term logarithmic formula. -/
example :
    ((klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) half)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) quarter) : EReal)) =
      (((1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3) : ℝ) : EReal) ∧
    0 ≤ binaryRelativeEntropy half quarter := by
  have h := klDiv_bernoulliReal_eq_binaryRelativeEntropy half quarter
  have hspec := (binaryRelativeEntropy_spec half quarter).2.2.2.1
    (by norm_num [half]) (by norm_num [half]) (by norm_num [quarter]) (by norm_num [quarter])
  refine ⟨?_, h.2.1⟩
  rw [h.1, hspec]
  norm_num [half, quarter]

end MathlibExtTest.InformationTheory.BernoulliRelativeEntropy
