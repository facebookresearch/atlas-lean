/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SelectedCovarianceBlocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for selected covariance blocks

A two-regressor, two-response corollary checks both covariance blocks, including all off-diagonal
entries, with nonzero intercepts and coefficients and positive definite regressor and residual
covariances. The selected regressor variance differs from the original variance.

## References

* A. C. Aitken, "Note on selection from a multivariate normal population",
  Proc. Edinburgh Math. Soc. (2) 4 (1935), 106–110, p. 109, equation (7)
  (received and read in 1934), https://doi.org/10.1017/S0013091500008063.
* D. N. Lawley, "A note on Karl Pearson's selection formulae",
  Proc. R. Soc. Edinburgh A 62 (1944), 28–30 (cited as 1943),
  https://doi.org/10.1017/S0080454100006385.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SelectedCovarianceBlocks

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
open Domains.Biology.StatisticalGenetics.SelectedCovarianceBlocks
open scoped ENNReal

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X E : Ω → Fin 2 → ℝ) (w : (Fin 2 → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hind : IndepFun X E μ)
    (hE2 : ∀ j, MemLp (fun ω => E ω j) 2 μ) (hw : Measurable w)
    (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1)
    (hX2 : ∀ i, MemLp (fun ω => X ω i) 2 (selectedMeasure μ X w))
    (hXX : ∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j)
      (selectedMeasure μ X w) = !![(3 : ℝ), 1; 1, 2] i j)
    (hEE : ∀ i j, covariance (fun ω => E ω i) (fun ω => E ω j) μ =
      !![(2 : ℝ), 1; 1, 5] i j)
    (hbase : covariance (fun ω => X ω 0) (fun ω => X ω 0) μ = 4) :
    let Y := response ![5, -7] !![2, -1; 3, 4] X E
    (∀ i j : Fin 2, covariance (fun ω => X ω i) (fun ω => Y ω j)
      (selectedMeasure μ X w) = !![(5 : ℝ), 13; 0, 11] i j) ∧
    (∀ i j : Fin 2, covariance (fun ω => Y ω i) (fun ω => Y ω j)
      (selectedMeasure μ X w) = !![(12 : ℝ), 16; 16, 88] i j) ∧
    covariance (fun ω => X ω 0) (fun ω => X ω 0) (selectedMeasure μ X w) ≠
      covariance (fun ω => X ω 0) (fun ω => X ω 0) μ := by
  obtain ⟨hXY, hYY⟩ := covariance_response_selected μ X E ![5, -7] !![2, -1; 3, 4]
    w hX hE hind hE2 hw hnorm hX2
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [hXY i j]
    simp_rw [hXX]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  · intro i j
    rw [hYY i j]
    simp_rw [hXX, hEE]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  · rw [hXX, hbase]
    norm_num

end DomainsTest.Biology.StatisticalGenetics.SelectedCovarianceBlocks
