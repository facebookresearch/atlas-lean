/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Triangular

/-!
# Feedback of the phase into the chemical potential
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

example {M : Model} (hM : M.Assumptions) {k : SpaceTime → ℝ}
    (hk : MemLp k 2 (volume.restrict M.Q)) :
    ∃ x y z, M.Principal 0 y 0 k x y z := by
  have hy : M.IsLoad 1 (fun _ y _ => y) := by
    refine ⟨fun _ _ _ _ h _ => h, ?_⟩
    intro x y z x' y' z' _ _ _ _ _ _
    filter_upwards with w
    rw [one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  have hc {f : SpaceTime → ℝ} (h : MemLp f 2 (volume.restrict M.Q)) :
      M.IsLoad 1 (fun _ _ _ => f) := by
    refine ⟨fun _ _ _ _ _ _ => h, ?_⟩
    intro x y z x' y' z' _ _ _ _ _ _
    filter_upwards with w
    rw [sub_self, abs_zero]
    positivity
  exact Model.principal_solution hM zero_le_one hy (hc MemLp.zero) (hc hk)
