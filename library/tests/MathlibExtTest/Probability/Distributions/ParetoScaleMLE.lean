/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ParetoScaleMLE
import Mathlib.Tactic.NormNum

/-! # Pareto scale likelihood on a sample above one -/

open ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory.ParetoScaleMLETests

private def sample : Fin 2 → ℝ := ![2, 4]

private theorem minimum : IsLeast (range sample) 2 := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> norm_num [sample]

-- Every other positive scale loses strictly, including scales inside the data range.
example (s : ℝ) (hs : 0 < s) (hne : s ≠ 2) :
    (∏ i, paretoPDF s 1 (sample i)) < ∏ i, paretoPDF 2 1 (sample i) :=
  prod_paretoPDF_lt_at_min sample zero_lt_one minimum (by norm_num) hs hne

example : IsMaxOn (fun s => ∏ i, paretoPDF s 1 (sample i)) (Ioi 0) 2 :=
  isMaxOn_prod_paretoPDF sample zero_lt_one minimum (by norm_num)

/-- For observations 2 and 4 the scale-2, unit-shape product is exactly 1/16. -/
public theorem cutoff_product :
    (∏ i, paretoPDF 2 1 ((![2, 4] : Fin 2 → ℝ) i)) = ENNReal.ofReal (1 / 16) := by
  norm_num [Fin.prod_univ_succ, paretoPDF, paretoPDFReal, Real.rpow_neg, Real.rpow_two,
    ← ENNReal.ofReal_mul]

example : (∏ i, paretoPDF 3 1 (sample i)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
  exact paretoPDF_of_lt (by norm_num [sample])

end ProbabilityTheory.ParetoScaleMLETests
