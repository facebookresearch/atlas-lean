/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LeukaemicStemCellAttractivity
import DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinction

/-! Lyapunov stability and global attraction at the extinction threshold. -/

open Filter Topology
open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction
open DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinction
open WantedExt.Biology.CancerGenomics.LeukaemicStemCellExtinctionWanted

-- Lyapunov stability includes the critical model. Above threshold it fails.
example : (exampleModel 1 one_pos).ZeroStable := by
  apply (Model.zeroStable_iff_no_nonzero_steadyState _).2
  rw [Model.exists_nonzero_steadyState_iff, example_threshold]
  exact lt_irrefl _

example : ¬ (exampleModel 2 two_pos).ZeroStable := by
  rw [Model.zeroStable_iff_no_nonzero_steadyState, Model.exists_nonzero_steadyState_iff,
    example_threshold, not_not]
  exact one_lt_two

-- At criticality the linearized eigenvalue vanishes, but both nonlinear populations still die out.
example {A : ℝ → ℝ} {Ω : ℝ → ℝ → ℝ} (sol : (exampleModel 1 one_pos).IsSolution A Ω) :
    Tendsto A atTop (𝓝 0) ∧ Tendsto (fun t => ∫ x in (0 : ℝ)..1, Ω x t) atTop (𝓝 0) := by
  have h : (exampleModel 1 one_pos).reproductionNumber = 1 := by
    simp [Model.reproductionNumber, Model.reproductionIntegral, exampleModel]
  exact zeroGloballyAttractive_of_reproductionNumber_le_one _ h.le A Ω sol

-- The strict subthreshold example does not require any initial population bound.
example : (exampleModel (1 / 2) one_half_pos).ZeroGloballyAttractive :=
  zeroGloballyAttractive_of_reproductionNumber_le_one _
    (le_of_not_gt fun h => one_half_lt_one.not_gt ((example_threshold _ one_half_pos).mp h))
