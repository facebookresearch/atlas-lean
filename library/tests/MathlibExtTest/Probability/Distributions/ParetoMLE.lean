/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.ParetoMLE

/-!
# Tests for maximum likelihood for the continuous Pareto power law

* Two observations `1, e²` with cutoff `1`: every exponent `α > 1` other than `2` has a smaller
  log-likelihood than `2`, and the log-likelihood at `3` is `2 log 2 - 6`.
* Three observations equal to the cutoff `2`: the log-likelihood is strictly increasing on
  `(1, ∞)`, not bounded above there, and has no maximizer there.
* The empty sample with cutoff `1`: the log-likelihood is not strictly increasing on `(1, ∞)`.
* One observation `1 / 2` below the cutoff `1`: the log-likelihood is `0` at every exponent and is
  not strictly concave on `(1, ∞)`.
* The Pareto law with scale `1` and shape `2 - 1` gives `[4, ∞)` the mass `1 / 4`.
-/

open ProbabilityTheory Real Set

namespace MathlibExtTest.Probability.Distributions.ParetoMLE

/-- Two observations `1, e²` with cutoff `1`: every exponent `α > 1` other than `2` has a smaller
log-likelihood than `2`. -/
example (α : ℝ) (hα : 1 < α) (hne : α ≠ 2) :
    paretoLogLikelihood 1 ![1, exp 2] α <
      paretoLogLikelihood 1 ![1, exp 2] 2 := by
  have hx : ∀ i : Fin 2, (1 : ℝ) ≤ ![1, exp 2] i := by
    intro i
    fin_cases i <;> simp [one_le_exp zero_le_two]
  have hS : ∑ i : Fin 2, log (![1, exp 2] i / 1) = 2 := by
    simp [Fin.sum_univ_two]
  have hhat : (1 : ℝ) + ((2 : ℕ) : ℝ) / 2 = 2 := by norm_num
  obtain ⟨-, -, -, -, -, hpos, -⟩ := paretoLogLikelihood_maximum two_pos one_pos hx
  have h := (hpos (by rw [hS]; norm_num)).2.2 α hα (by rw [hS, hhat]; exact hne)
  rwa [hS, hhat] at h

/-- Two observations `1, e²` with cutoff `1`: the log-likelihood at the exponent `3` is
`2 log 2 - 6`. -/
example : paretoLogLikelihood 1 ![1, exp 2] 3 = 2 * log 2 - 6 := by
  have hx : ∀ i : Fin 2, (1 : ℝ) ≤ ![1, exp 2] i := by
    intro i
    fin_cases i <;> simp [one_le_exp zero_le_two]
  rw [paretoLogLikelihood_eq one_pos hx (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

/-- Three observations equal to the cutoff `2`: the log-likelihood is strictly increasing on
`(1, ∞)`, not bounded above there, and has no maximizer there. -/
example : StrictMonoOn (paretoLogLikelihood 2 ![2, 2, 2]) (Ioi 1) ∧
    ¬BddAbove (paretoLogLikelihood 2 ![2, 2, 2] '' Ioi 1) ∧
    ¬∃ α ∈ Ioi 1, IsMaxOn (paretoLogLikelihood 2 ![2, 2, 2]) (Ioi 1) α := by
  have hx : ∀ i : Fin 3, (2 : ℝ) ≤ ![2, 2, 2] i := by
    intro i
    fin_cases i <;> simp
  have hS : ∑ i : Fin 3, log (![2, 2, 2] i / 2) = 0 := by
    simp [Fin.sum_univ_three]
  obtain ⟨-, -, -, -, -, -, hzero⟩ := paretoLogLikelihood_maximum (by norm_num) two_pos hx
  exact (hzero hS).2

/-- The empty sample with cutoff `1`: the log-likelihood is not strictly increasing on `(1, ∞)`. -/
example : ¬StrictMonoOn (paretoLogLikelihood 1 (![] : Fin 0 → ℝ)) (Ioi 1) := by
  intro h
  have key := h (show (2 : ℝ) ∈ Ioi 1 by norm_num) (show (3 : ℝ) ∈ Ioi 1 by norm_num)
    (by norm_num)
  simp [paretoLogLikelihood_def] at key

/-- One observation `1 / 2` below the cutoff `1`: the log-likelihood is `0` at every exponent. -/
example (α : ℝ) : paretoLogLikelihood 1 ![1 / 2] α = 0 := by
  simp [paretoLogLikelihood_def, paretoPDFReal]
  norm_num

/-- One observation `1 / 2` below the cutoff `1`: the log-likelihood is not strictly concave on
`(1, ∞)`. -/
example : ¬StrictConcaveOn ℝ (Ioi 1) (paretoLogLikelihood 1 ![1 / 2]) := by
  intro h
  have key := h.2 (show (2 : ℝ) ∈ Ioi 1 by norm_num) (show (3 : ℝ) ∈ Ioi 1 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp [paretoLogLikelihood_def, paretoPDFReal] at key
  norm_num at key

/-- The Pareto law with scale `1` and shape `2 - 1` gives `[4, ∞)` the mass `1 / 4`. -/
example : (paretoMeasure 1 (2 - 1)).real (Ici 4) = 1 / 4 := by
  rw [paretoMeasure_real_Ici one_pos (by norm_num) (by norm_num), div_one,
    show -((2 : ℝ) - 1) = -1 by norm_num, rpow_neg_one]
  norm_num

end MathlibExtTest.Probability.Distributions.ParetoMLE
