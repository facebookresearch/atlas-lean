/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Separation

/-!
# Tests for phase increments
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

example {M : Model} (hM : M.Assumptions) {u : Control} {μ φ σ : SpaceTime → ℝ}
    (hu : MemLp u.1 ⊤ (volume.restrict M.Q)) (hy : M.IsStateSolution u μ φ σ) :
    ∃ x y z, M.IsLinearizedSolution u μ φ σ 0 x y z ∧ y =ᵐ[volume.restrict M.Q] 0 := by
  obtain ⟨_, _, h⟩ := Model.linear_response hM hy hu
  obtain ⟨x, y, z, hl, hr⟩ := h 0 MemLp.zero MemLp.zero
  refine ⟨x, y, z, hl, ?_⟩
  filter_upwards [hr.2.2.2.2] with w hw
  simpa [Model.size] using hw
