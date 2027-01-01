/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.StepEnergy

/-!
# Unit coefficients in the adjoint energy bound

Test a two-step trajectory from the time horizon one with zero source.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {Ω : Set (E 3)} : ∃ K : ℝ, ∀ x : ℕ → Node Ω,
    (x 0).size ≤ 1 → (x 0).dp = 0 → (x 0).dr = 0 →
    (∀ i, ∃ P Q R, Advances 1 1 1 (1 / 2) 0 (x i) (x (i + 1)) P Q R) →
    (x 2).size ≤ K := by
  obtain ⟨K, _, hK⟩ :=
    exists_energy_bound (Ω := Ω) (T := 1) one_pos one_pos zero_le_one zero_le_one
  refine ⟨K, fun x hx hp hr h => ?_⟩
  have ht := hK (1 / 2) (by norm_num) (by norm_num) x (fun _ => 0) hx hp hr
    (fun i => ⟨le_rfl, h i⟩) 2 (by norm_num) (by simp)
  refine le_trans (le_add_of_nonneg_right ?_) ht
  exact Finset.sum_nonneg fun i _ => by unfold dissipation jump speed; positivity
