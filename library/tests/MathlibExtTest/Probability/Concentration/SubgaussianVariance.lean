/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.SubgaussianVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Probability.Concentration.SubgaussianVariance`

* A variable with values in `[0, 1]` is sub-Gaussian around its mean with proxy `1/4`
  (Hoeffding's lemma), so its variance is at most `1/4`.
* An indicator of one Boolean coordinate has bounded difference `1`, so its variance under any
  probability measure is at most `1/4`.
-/

namespace MathlibExtTest.SubgaussianVariance

open MeasureTheory ProbabilityTheory

open scoped NNReal

-- Test section: a variable with values in `[0, 1]` has variance at most `1/4`.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    variance X μ ≤ 1 / 4 := by
  have h := (hasSubgaussianMGF_of_mem_Icc hX h01).memLp_two_and_integral_sq_le_and_variance_le
  rw [variance_sub_const hX.aestronglyMeasurable] at h
  refine h.2.2.trans_eq ?_
  norm_num

-- Test section: the indicator of the only coordinate of `Fin 1 → Bool` has variance at most `1/4`
-- under any probability measure on the coordinate.
example (ν : Measure Bool) [IsProbabilityMeasure ν] :
    variance (fun x : Fin 1 → Bool => if x 0 then (1 : ℝ) else 0) (Measure.pi fun _ => ν) ≤
      1 / 4 := by
  have hf : Measurable fun x : Fin 1 → Bool => if x 0 then (1 : ℝ) else 0 :=
    (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
      (measurable_pi_apply 0)
  have h01 : ∀ b : Bool, 0 ≤ (if b then (1 : ℝ) else 0) ∧ (if b then (1 : ℝ) else 0) ≤ 1 := by
    intro b; cases b <;> norm_num
  have hfc : ∀ (x : Fin 1 → Bool) (i : Fin 1) (y : Bool),
      |(if Function.update x i y 0 then (1 : ℝ) else 0) - (if x 0 then 1 else 0)| ≤
        (fun _ => (1 : ℝ≥0)) i := by
    intro x i y
    have h1 := h01 (Function.update x i y 0)
    have h2 := h01 (x 0)
    simp only [NNReal.coe_one]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have h := memLp_two_and_variance_le_of_bounded_differences (μ := fun _ => ν) hf hfc
  refine h.2.trans_eq ?_
  norm_num

end MathlibExtTest.SubgaussianVariance
