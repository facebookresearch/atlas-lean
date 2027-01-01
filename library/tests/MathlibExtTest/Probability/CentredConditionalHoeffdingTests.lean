/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CentredConditionalHoeffding
import Mathlib.Tactic

/-!
# Tests for the centred conditional Hoeffding lemma

* A variable with values in $[0, 1]$ has, given any σ-algebra, the conditional exponential moment
  of $X - m$ at $t = 2$ at most $e^{1/2}$.
* For a variable with values in $[c, c]$ the bound is $e^0 = 1$.

The examples assume a finite measure, a sub-σ-algebra and an almost everywhere measurable
variable with values in the interval almost everywhere.
-/

namespace MathlibExtTest.Probability.CentredConditionalHoeffding

open MeasureTheory MathlibExt.Probability.CentredConditionalHoeffding

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {m : MeasurableSpace Ω}

/-- A variable with values in $[0, 1]$ has, given any σ-algebra, the conditional exponential moment
of $X - m$ at $t = 2$ at most $e^{1/2}$. -/
example (hm : m ≤ m0) {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    μ[fun ω => Real.exp (2 * (X ω - μ[X | m] ω)) | m] ≤ᵐ[μ] fun _ => Real.exp (1 / 2) := by
  have h := condExp_exp_mul_sub_condExp_le hm hX hb 2
  norm_num at h
  exact h

/-- For a variable with values in $[c, c]$ the bound is $e^0 = 1$. -/
example (hm : m ≤ m0) {X : Ω → ℝ} (hX : AEMeasurable X μ) {c : ℝ}
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc c c) (t : ℝ) :
    μ[fun ω => Real.exp (t * (X ω - μ[X | m] ω)) | m] ≤ᵐ[μ] fun _ => 1 := by
  have h := condExp_exp_mul_sub_condExp_le hm hX hb t
  simpa using h

end MathlibExtTest.Probability.CentredConditionalHoeffding
