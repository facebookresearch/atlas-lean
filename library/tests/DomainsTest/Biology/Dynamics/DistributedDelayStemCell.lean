/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.DistributedDelayStemCell
import Mathlib.Tactic.NormNum

/-! # Tests for stem cell equilibria with a uniform delay -/

open Domains.Biology.Dynamics.DistributedDelayStemCell
open Domains.Biology.Dynamics.BurnsTannock (entryRate)

private noncomputable def sample : Parameters :=
  ⟨4, 3, 3, 2, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- With a nonzero lower endpoint and width four, half effect gives the steady density.
example : IsSolution sample (fun _ => 3) := by
  rw [isSolution_const_iff]
  norm_num [sample, entryRate]

example : HasDerivAt (fun x : ℝ => entryRate 4 3 3 x * x) (-1) 3 := by
  have hx : IsSolution sample (fun _ => 3) := by
    refine ((positive_equilibrium_iff sample 3).mpr ?_).2
    norm_num [sample]
  have hd := hasDerivAt_entryFlux sample (by norm_num : (0 : ℝ) < 3) hx
  norm_num [sample] at hd
  exact hd

-- At equality there is no positive equilibrium, but zero remains a solution.
example : let p := { sample with δ := 4, loss_pos := by norm_num }
    IsSolution p (fun _ => 0) ∧ ¬∃ q, 0 < q ∧ IsSolution p (fun _ => q) := by
  dsimp only
  rw [exists_positive_equilibrium_iff, isSolution_const_iff]
  norm_num [sample]

-- A point mass samples the past rather than returning zero for a zero-width integral.
example : daughterFlux { sample with τmin := 5, min_nonneg := by norm_num, ordered := le_rfl }
    (fun t => t + 3) 5 = 12 := by
  norm_num [daughterFlux, sample, entryRate]
