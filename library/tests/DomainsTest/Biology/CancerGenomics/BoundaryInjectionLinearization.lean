/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization
import DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

/-!
# A nonzero direction on the unit interval

The background is the steady normal-cell state at capacity, not the zero state. At zero
injection the cost is already zero. The unit direction activates the switch, so the zero
variation cannot witness existence.
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.BoundaryDrugInjection
open DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

example : ∃ Y : State 1, modelN1.IsLinearizedSolution (fun _ _ => 0) (fun _ _ => 1) 1 stateN1 Y ∧
    Y ≠ state₀ 1 := by
  have hm : modelN1.Hypotheses 1 1 1 1 := by
    refine { model₀_hypotheses with init_memLp := fun j => ?_, init_nonneg := fun j => ?_ }
    · exact memLp_top_const _
    · filter_upwards with x
      simp [modelN1]; split <;> simp
  have hu : modelN1.IsOptimalRate 1 1 2 0 (fun _ _ => 0) stateN1 := by
    refine ⟨zero_mem_admissibleRates_ball, isWeakSolution_stateN1, ?_, ?_⟩
    · intro t _
      norm_num [modelN1, model₀, stateN1, state₀, setIntegral_const, measureReal_def,
        volume_ball_one]
    · intro v Y _ hY _
      refine le_trans cost_state₀_zero.le (cost_nonneg v (by norm_num) ?_)
      filter_upwards [hY.1 1 ⟨zero_le_one, le_rfl⟩] with x hx
      exact hx 1
  have hv : (fun _ _ => 1) ∈ admissibleRates modelN1.Ω 1 1 :=
    ⟨aestronglyMeasurable_const, .of_forall fun _ => ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨Y, hY⟩ := exists_isLinearizedSolution modelN1 hm diffusivityHolder_model₀
    (fun _ _ _ => contDiff_const) (fun _ _ => contDiff_const) consumptionLipschitz_model₀
    one_pos (inputBound_zero 1) zero_lt_one hu hv
  exact ⟨Y, hY, fun he => not_isLinearizedSolution_stateN1 (he ▸ hY)⟩
