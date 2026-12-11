/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimatorUnbiased

/-! # Tests for unbiased estimation of squared linkage disequilibrium -/

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)

-- At the smallest allowed sample size the result includes laws with two empty cells.
example :
    let f : Bool × Bool → ℝ := fun g ↦ if g.1 = g.2 then 1 / 2 else 0
    ∫ c, linkageDiseqSqEstimator c ∂(multinomial 4 f
      (by intro g; dsimp [f]; split <;> norm_num)
      (by norm_num [f, Fintype.sum_prod_type])).toMeasure = 1 / 16 := by
  intro f
  rw [integral_linkageDiseqSqEstimator le_rfl]
  norm_num [f, linkageDiseq]

-- Observing one of each cell gives a negative estimate even though the expectation is a square.
example : linkageDiseqSqEstimator (fun _ ↦ 1) = -1 / 12 := by
  norm_num [linkageDiseqSqEstimator, Fintype.sum_prod_type]

private def freq : Bool × Bool → ℚ
  | (true, true) => 4 / 10
  | (true, false) => 1 / 10
  | (false, true) => 2 / 10
  | (false, false) => 3 / 10

-- Under independent sampling of six draws from the four cell probabilities above, the corrected
-- estimator has expectation 1/100.
example : ∫ c, linkageDiseqSqEstimator c ∂(multinomial 6 (fun g ↦ (freq g : ℝ))
    (by rintro ⟨_ | _, _ | _⟩ <;> norm_num [freq])
    (by norm_num [Fintype.sum_prod_type, freq])).toMeasure = 1 / 100 := by
  rw [integral_linkageDiseqSqEstimator (by decide : 4 ≤ 6)]
  norm_num [linkageDiseq, freq]

-- Compare the plug-in square on the same law, summing its rational mass over the count vectors.
private def plugin (c : Bool × Bool → ℕ) : ℚ :=
  (((c (true, true) : ℚ) * c (false, false) - c (true, false) * c (false, true)) / 36) ^ 2

example : ∑ c ∈ piAntidiag univ 6,
    (plugin c : ℝ) * multinomialReal 6 (fun g ↦ (freq g : ℝ)) c = 31 / 2160 := by
  have value : ∑ c ∈ piAntidiag univ 6,
      plugin c * ((Nat.multinomial univ c : ℚ) * ∏ g, freq g ^ c g) = 31 / 2160 := by
    rw [← map_sym_eq_piAntidiag]
    decide +kernel
  have h := congrArg (fun z : ℚ ↦ (z : ℝ)) value
  push_cast at h
  rw [← h]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [multinomialReal, ite_eq_left (mem_piAntidiag.mp hc).1]
