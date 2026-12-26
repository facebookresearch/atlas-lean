/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Reconstruction

/-!
# Refinement and estimates of the reconstructed trajectories

On the unit time interval, check uniform squared norm bounds on component zero
of the middle gradient and the first field's difference quotient along a refining family.
-/

open Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {Ω : Set (E 3)} (D : Data Ω 1) :
    ∃ (R : ℕ → Run D) (K : ℝ), Tendsto (fun i => (R i).grid.h) atTop (𝓝 0) ∧
      ∀ i, ‖(R i).rate Node.p‖ ^ 2 ≤ K ∧
        ‖(R i).current (fun x => x.dq 0)‖ ^ 2 ≤ K / D.b := by
  obtain ⟨R, hr⟩ := exists_fine_runs D one_pos
  obtain ⟨K, _, hK⟩ := Run.exists_bound D
  refine ⟨R, K, hr, fun i => ⟨(hK _).rate Node.p ?_, (hK _).gradient Node.dq D.hb ?_ 0⟩⟩
  · exact fun _ _ _ => le_add_of_nonneg_right (sq_nonneg _)
  · intro x
    exact (le_add_of_nonneg_left (mul_nonneg D.ha.le (sq_nonneg _))).trans
      (le_add_of_nonneg_right (sq_nonneg _))
