/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Scheme

/-!
# Discrete adjoint on a single interval

The first three updates use the prescribed terminal values, including the L²
middle datum. The uniform bound also applies at the updated node.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

private noncomputable def grid : Grid 1 := ⟨1, 1, one_pos, by norm_num⟩

example {Ω : Set (E 3)} (D : Data Ω 1) :
    ∃ (x : ℕ → Node Ω) (K : ℝ), D.Trajectory grid x ∧
      (x 0).p = 0 ∧ (x 0).q = D.terminal ∧ (x 0).r = 0 ∧
      IsStep D.b D.terminal (D.middle grid 0 D.start (x 1).p (x 1).r) (x 1).q (x 1).dq ∧
      (x 1).size + dissipation D.a D.b 1 (x 0) (x 1) ≤ K := by
  obtain ⟨x, hx⟩ := D.exists_trajectory grid
  obtain ⟨K, _, h⟩ := D.exists_trajectory_bound
  refine ⟨x, K, hx, by rw [hx.initial]; rfl, by rw [hx.initial]; rfl, by rw [hx.initial]; rfl,
    ?_, ?_⟩
  · simpa [grid, hx.initial, Data.start] using (hx.step 0).q
  · simpa [grid] using h grid le_rfl x hx 1 le_rfl
