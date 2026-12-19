/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.FairBinomialSmallerPart
import Mathlib.Tactic

/-! Boundary checks and a strict example for the smaller count. -/

open ProbabilityTheory MeasureTheory
open scoped unitInterval

namespace MathlibExtTest.Probability.FairBinomialSmallerPart

private noncomputable def fair : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- One trial always leaves one class empty; the lower bound really needs its cutoff.
example : ¬ (1 / 4 : ℝ) ≤ ∫ x, min x (1 - x) ∂Bin(ℝ, 1, fair) := by
  rw [integral_map_cast_binomial]
  norm_num [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose, min_def, fair, smul_eq_mul]

example : (∫ x, min x (2 - x) ∂Bin(ℝ, 2, fair)) = (1 / 2 : ℝ) := by
  have h := integral_min_sub_of_hasLaw_fair_binomial (k := 2) (by decide) HasLaw.id
  norm_num at h
  exact h.2

-- The theorem also applies to an arbitrary realization, not merely the identity random variable.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, 3, fair) P) : (∫ ω, min (X ω) (3 - X ω) ∂P) = (3 / 4 : ℝ) := by
  have h := integral_min_sub_of_hasLaw_fair_binomial (k := 3) (by decide) hX
  exact h.2.mpr (Or.inr rfl)

-- Direct evaluation at six trials gives a strictly larger mean than six quarters.
example : (∫ x, min x (6 - x) ∂Bin(ℝ, 6, fair)) = (33 / 16 : ℝ) := by
  norm_num [integral_map_cast_binomial, ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ, Nat.choose, min_def, fair, smul_eq_mul]

#print axioms ProbabilityTheory.integral_min_sub_of_hasLaw_fair_binomial

end MathlibExtTest.Probability.FairBinomialSmallerPart
