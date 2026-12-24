/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.GchromVAR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A two-peak g-chromVAR example

The two peaks have equal mean accessibility and GC content. For sample zero their observed
counts are 3 and 1, versus expected counts of 2 and 2. Trait weights 3/4 and 1/4 give a raw
deviation of 1/4 (equal weights would give zero). The two background maps send both peaks
to the first or the second peak. Their deviations are 1/2 and -1/2, so the sample variance
is 1/2, not the population variance 1/4.
-/

namespace DomainsTest.Biology.StatisticalGenetics.GchromVAR

open WantedExt.Biology.StatisticalGenetics.GchromVARWanted

private def counts (i j : Fin 2) : ℝ := if i = j then 3 else 1

private noncomputable def weights (i : Fin 2) (_k : Fin 1) : ℝ :=
  if i = 0 then 3 / 4 else 1 / 4

private def bg (b _i : Fin 2) : Fin 2 := b

private theorem expected (i j : Fin 2) : expectedCounts counts i j = 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [expectedCounts, counts, Fin.sum_univ_two]

private theorem raw : rawDeviation counts weights (expectedCounts counts) 0 0 = 1 / 4 := by
  norm_num [rawDeviation, expected, counts, weights, Fin.sum_univ_two]

private theorem bg_value (b : Fin 2) :
    backgroundDeviation counts weights (expectedCounts counts) bg b 0 0 =
      if b = 0 then 1 / 2 else -(1 / 2) := by
  fin_cases b <;>
    norm_num [backgroundDeviation, rawDeviation, applyBackgroundMap, expected, counts, weights,
      bg, Fin.sum_univ_two]

private theorem sd :
    backgroundSD (fun b => backgroundDeviation counts weights (expectedCounts counts) bg b 0 0) =
      Real.sqrt (1 / 2) := by
  norm_num [backgroundSD, bg_value, Finset.expect_eq_sum_div_card, Fin.sum_univ_two]

private theorem matched : backgroundMatched counts bg (fun _ => 0) 0 0 := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  intro b i
  fin_cases b <;> fin_cases i <;> norm_num [meanAccessibility, counts, bg, Fin.sum_univ_two]

private noncomputable def result :=
  gchromVAR counts weights bg (fun _ => 0) 0 0
    (by intro i j; unfold counts; split <;> norm_num)
    (by intro i k; unfold weights; split <;> norm_num)
    (by norm_num [counts, Fin.sum_univ_two]) (by decide) matched 0 0
    (by norm_num [expected, weights, Fin.sum_univ_two])
    (by intro b; norm_num [applyBackgroundMap, expected, weights, Fin.sum_univ_two])
    (by rw [sd]; exact Real.sqrt_pos.2 (by norm_num))

private theorem score_eq : result.val.1 = (1 / 4) / Real.sqrt (1 / 2) := by
  rw [result.property.1, biasCorrectedEnrichment, raw, sd]
  norm_num [Finset.expect_eq_sum_div_card, Fin.sum_univ_two, bg_value]

example : result.val.2 = 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    ((1 / 4) / Real.sqrt (1 / 2)) := by
  rw [result.property.2, score_eq, oneSidedNormalPValue]

-- With no fragments the expected counts are totalized, but the construction needs a positive total.
example (i j : Fin 2) : expectedCounts (fun (_ _ : Fin 2) => 0) i j = 0 := by
  simp [expectedCounts]

end DomainsTest.Biology.StatisticalGenetics.GchromVAR
