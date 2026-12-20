/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.StrongLotkaVolterraSeparatrix
import Mathlib.Tactic.NormNum

@[expose] public section

open PopulationDynamics.StrongCompetition
open Filter Topology

-- The saddle height cannot itself be in the basin of (0,1): at the saddle there is a
-- constant solution. A section of the strictly upper basin is an open ray, not a closed one.
example : let p : ℝ × ℝ := (1 / 3, 1 / 3)
    coexistence 2 2 = p ∧ field 2 2 1 p = 0 ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ => p) (field 2 2 1 p) t) ∧
      ¬ Tendsto (fun _ : ℝ => p) atTop (𝓝 (0, 1)) := by
  dsimp only
  have h : field 2 2 1 (1 / 3, 1 / 3) = 0 := by norm_num [field, Prod.ext_iff]
  refine ⟨by norm_num [coexistence], h, fun t => h ▸ hasDerivAt_const t _, fun ht => ?_⟩
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num [Prod.ext_iff] at he

-- Asymmetric parameters distinguish the two nullclines and their common zero.
example : coexistence 2 3 = (1 / 5, 2 / 5) ∧ field 2 3 4 (1 / 5, 2 / 5) = 0 := by
  norm_num [coexistence, field, Prod.ext_iff]

-- At equal growth with asymmetric competition the stable ray has slope two, not one.
example : ¬ ∃ z : ℝ → ℝ × ℝ, z 0 = (1, 1) ∧
    MathlibExt.Analysis.ODE.IsForwardSolution (field 2 3 1) z ∧
    Tendsto z atTop (𝓝 (coexistence 2 3)) := by
  intro h
  have he := (equal_growth_stable_set (α := 2) (β := 3) (x := 1) (y := 1)
    (by norm_num) (by norm_num) (by norm_num)).1 h
  norm_num [coexistence] at he
