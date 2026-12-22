/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
import Domains.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.Markov

/-!
# Tests for the mean first-arrival time of a neutral allele

The neutral Wright–Fisher realization `modifiedProcess` solves the martingale problem with
`σ = 0` from every start, so both parts of `neutral_mean_first_arrival_time` apply to it. Started
at `1/4`, it reaches `1/2` before it is lost with probability `1/2`, and the conditional mean time
to do so is `2 (log (1/2) - 3 log (3/4))`. The realizations started at `p ∈ (0, 1/2)` form a family
as in the limit statement, so that mean tends to `2 (1 + log (1/2))` as the start decreases to `0`.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped NNReal unitInterval
open Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralWrightFisherRaw
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival

-- The start `1/4`, as a point of the unit interval.
private noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

-- Started at `1/4`, the realization reaches `1/2` before `0` with probability `1/2`, and the
-- conditional mean time to do so is `2 (log (1/2) - 3 log (3/4))`.
example :
    (rawMeasure quarter).real {ω | hittingAfter (modifiedProcess quarter) {1 / 2} 0 ω <
        hittingAfter (modifiedProcess quarter) {0} 0 ω} = 1 / 2 ∧
      ∫ ω, ((hittingAfter (modifiedProcess quarter) {1 / 2} 0 ω).untopA : ℝ)
          ∂(rawMeasure quarter)[|{ω | hittingAfter (modifiedProcess quarter) {1 / 2} 0 ω <
            hittingAfter (modifiedProcess quarter) {0} 0 ω}] =
        2 * (log (1 / 2) - 3 * log (3 / 4)) := by
  have h := (neutral_mean_first_arrival_time (x := 1 / 2) (by norm_num) (by norm_num)).1
    (p := 1 / 4) (by norm_num) (by norm_num) (isWrightFisherSolution_zero_modifiedProcess quarter)
    (ae_of_all _ fun ω => by simp [quarter])
  refine ⟨by rw [h.1]; norm_num, ?_⟩
  rw [h.2.2]
  norm_num

-- The start `p`, clamped to the unit interval.
private noncomputable def start (p : ℝ) : I := projIcc 0 1 zero_le_one p

-- The realizations started at `p ∈ (0, 1/2)` form a family as in the limit statement: the
-- conditional mean time to reach `1/2` tends to `2 (1 + log (1/2))` as `p ↓ 0`.
example :
    Tendsto (fun p => ∫ ω, ((hittingAfter (modifiedProcess (start p)) {1 / 2} 0 ω).untopA : ℝ)
        ∂(rawMeasure (start p))[|{ω | hittingAfter (modifiedProcess (start p)) {1 / 2} 0 ω <
          hittingAfter (modifiedProcess (start p)) {0} 0 ω}])
      (𝓝[>] 0) (𝓝 (2 * (1 + log (1 / 2)))) := by
  have h := (neutral_mean_first_arrival_time (x := 1 / 2) (by norm_num) (by norm_num)).2
    (fun p => rawMeasure (start p)) (fun p => naturalFiltration (start p))
    (fun p => modifiedProcess (start p)) fun p hp =>
      ⟨inferInstance, isWrightFisherSolution_zero_modifiedProcess _, ae_of_all _ fun ω => by
        rw [modifiedProcess_zero, start,
          projIcc_of_mem zero_le_one ⟨hp.1.le, by linarith [hp.2]⟩]⟩
  have hlim : (2 : ℝ) * (1 + (1 - 1 / 2) / (1 / 2) * log (1 - 1 / 2)) = 2 * (1 + log (1 / 2)) := by
    norm_num
  rwa [hlim] at h

end DomainsTest.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
