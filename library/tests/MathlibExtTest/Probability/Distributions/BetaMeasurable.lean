/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaMeasurable

/-! Tests for the beta law as a function of its parameters: measurability in one parameter, and
the open unit interval carrying every beta law, including one with a nonpositive parameter. -/

open MeasureTheory

namespace MathlibExtTest.Probability.Distributions.BetaMeasurable

open ProbabilityTheory

/-- The Beta law depends measurably on one parameter with the other fixed. -/
example (b : ℝ) : Measurable fun a : ℝ ↦ betaMeasure a b := by
  have h : Measurable fun a : ℝ ↦ (a, b) := by fun_prop
  -- Elaborated without its expected type, which would send the unifier into `betaMeasure`.
  have h' := measurable_betaMeasure.comp h
  exact h'

/-- `Beta(2, 3)` gives no mass outside `(0, 1)`. -/
example : betaMeasure 2 3 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 :=
  ae_iff.1 (ae_mem_Ioo_betaMeasure 2 3)

/-- The statement does not need positive parameters. -/
example : ∀ᵐ x ∂betaMeasure (-1) 0, 0 < x ∧ x < 1 :=
  ae_mem_Ioo_betaMeasure (-1) 0

end MathlibExtTest.Probability.Distributions.BetaMeasurable
