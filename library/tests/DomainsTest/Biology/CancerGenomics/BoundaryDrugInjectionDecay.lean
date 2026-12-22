/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjectionDecay
public import DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection

/-! # Drug decay on the unit interval

The zero state with zero input realises the hypotheses, including a uniform bound of zero.
The endpoint `p = 1` needs no strict inequality on the exponent.
-/

open MeasureTheory Filter Topology
open DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection
open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (tendsto_eLpNorm_drug)

public theorem DomainsTest.Biology.CancerGenomics.BoundaryDrugInjection.zero_input_decay_one :
    Tendsto (fun t => eLpNorm ((state₀ 1).U t) 1 (volume.restrict model₀.Ω)) atTop (𝓝 0) :=
  tendsto_eLpNorm_drug model₀ model₀_hypotheses (fun _ _ => 0) (fun τ _ => inputBound_zero τ)
    inputVanishes_zero (state₀ 1) isGlobalWeakSolution_state₀ (boundedBy_state₀ model₀.Ω) le_rfl
    ENNReal.one_ne_top
