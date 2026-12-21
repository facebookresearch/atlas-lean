/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SelectionStringency
import Mathlib.Tactic.NormNum

/-! # Regression checks for the two-parent model of selection stringency

Two mutants whose fitness effects are the coordinates under `effectLaw`. At rate `1` for both,
with no mutant of the less-fit parent the expected maximum fitness is `3/2`, and with one
mutant of a parent `Δx = 1` behind it is smaller. At rates `2` and `1` with `Δx = 1`, the maximum
fitness is at most `0` with probability `0`. With `Δx = 0`, every split gives the same maximum
fitness. -/

namespace DomainsTest.Biology.PopulationGenetics.SelectionStringency

open MeasureTheory ProbabilityTheory Domains.Biology.PopulationGenetics.SelectionStringency
open MathlibExt.Biology.PopulationGenetics.Coalescent.SFSFuCovariance (harm)

private theorem harm_two : harm 2 = 3 / 2 := by
  rw [harm, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  norm_num

/-- No mutant of the less-fit parent, rate `1`: the expected maximum fitness is `3/2`. -/
example : ∫ ω, maxFitness 1 0 (fun i (ω : Fin 2 → ℝ) => ω i) ω ∂(effectLaw 2 0 1 1) = 3 / 2 := by
  obtain ⟨hP, hind, hlaw⟩ := effectLaw_coords 2 0 one_pos one_pos
  obtain ⟨-, hequal⟩ := maxFitness_law_and_stringency (by norm_num)
    (fun i => measurable_pi_apply i) hind zero_le_one
  rw [(hequal 1 one_pos (by simpa using hlaw)).1, harm_two, div_one]

/-- One mutant of a parent `Δx = 1` behind, rate `1`: the expected maximum is below `3/2`. -/
example : ∫ ω, maxFitness 1 1 (fun i (ω : Fin 2 → ℝ) => ω i) ω ∂(effectLaw 2 0 1 1) < 3 / 2 := by
  obtain ⟨hP, hind, hlaw⟩ := effectLaw_coords 2 0 one_pos one_pos
  obtain ⟨-, hequal⟩ := maxFitness_law_and_stringency (by norm_num)
    (fun i => measurable_pi_apply i) hind zero_le_one
  obtain ⟨hmean, hsplit⟩ := hequal 1 one_pos (by simpa using hlaw)
  rw [← harm_two, ← div_one (harm 2), ← hmean]
  exact (hsplit 1).2.2.2 one_pos le_rfl

/-- Rates `2` and `1`, `Δx = 1`: the maximum fitness is at most `0` with probability `0`. -/
example : (effectLaw 2 1 2 1).real
    {ω | maxFitness 1 1 (fun i (ω : Fin 2 → ℝ) => ω i) ω ≤ 0} = 0 := by
  obtain ⟨hP, hind, hlaw⟩ := effectLaw_coords 2 1 two_pos one_pos
  obtain ⟨hcdf, -⟩ := maxFitness_law_and_stringency (by norm_num)
    (fun i => measurable_pi_apply i) hind zero_le_one
  rw [hcdf 1 (by norm_num) 2 1 two_pos one_pos hlaw 0, cdf_expMeasure_eq one_pos,
    ite_eq_left le_rfl]
  simp

/-- With `Δx = 0` every split gives the same maximum fitness. -/
example (nlow : ℕ) (Y : Fin 2 → (Fin 2 → ℝ) → ℝ) (ω : Fin 2 → ℝ) :
    maxFitness 0 nlow Y ω = maxFitness 0 0 Y ω := by
  simp [maxFitness]

end DomainsTest.Biology.PopulationGenetics.SelectionStringency
