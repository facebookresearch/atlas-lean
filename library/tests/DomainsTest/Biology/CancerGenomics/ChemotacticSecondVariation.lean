/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticSecondVariation
import DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl

/-!
# Quadratic growth at the zero control for the unit ball model
-/

open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
open WantedExt.Biology.CancerGenomics.ChemotacticTumourSecondOrderWanted

example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ u ∈ witness.admissibleControls witnessBox,
    witness.supNorm u ≤ ENNReal.ofReal b → ∀ μ φ σ : SpaceTime → ℝ,
      witness.IsStateSolution u μ φ σ →
      witness.cost witnessCost 0 0 + a * witness.l2NormSq u ≤ witness.cost witnessCost φ u := by
  simpa only [sub_zero] using secondOrder_sufficient witness witness_assumptions witnessCost
    witnessCost_assumptions rfl witnessBox witnessBox_assumptions 0 zero_mem_witness_admissible
    0 0 0 witness_isStateSolution 0 0 0 witness_isAdjointSolution witness_firstOrder 1 1
    one_pos one_pos witness_coercive
