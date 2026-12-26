/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AttainedSecurityLevels
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! # Pure security levels with and without a saddle -/

open Set MathlibExt.GameTheory.AttainedSecurityLevels
open scoped unitInterval

private noncomputable def table : C(Fin 2 × Fin 3, ℝ) :=
  ⟨fun z => (!![2, 9, -1; 6, 0, 4] : Matrix (Fin 2) (Fin 3) ℝ) z.1 z.2,
    continuous_of_discreteTopology⟩

-- Every row can be held to at most zero; every column concedes at least four.
example : (⨆ x, ⨅ y, table (x, y)) < ⨅ y, ⨆ x, table (x, y) ∧
    ¬ ∃ a b, IsSaddlePointOn univ univ (fun y x => table (x, y)) b a := by
  have hr (x : Fin 2) : ∃ y, table (x, y) ≤ 0 := by
    fin_cases x
    · exact ⟨2, by norm_num [table]⟩
    · exact ⟨1, by norm_num [table]⟩
  have hc (y : Fin 3) : ∃ x, 4 ≤ table (x, y) := by
    fin_cases y
    · exact ⟨1, by norm_num [table]⟩
    · exact ⟨0, by norm_num [table]⟩
    · exact ⟨1, by norm_num [table]⟩
  have hlt : (⨆ x, ⨅ y, table (x, y)) < ⨅ y, ⨆ x, table (x, y) := calc
    (⨆ x, ⨅ y, table (x, y)) ≤ 0 := ciSup_le fun x => by
      obtain ⟨y, hy⟩ := hr x
      exact (ciInf_le (Set.finite_range _).bddBelow y).trans hy
    _ < 4 := by norm_num
    _ ≤ ⨅ y, ⨆ x, table (x, y) := le_ciInf fun y => by
      obtain ⟨x, hx⟩ := hc y
      exact hx.trans (le_ciSup (Set.finite_range (fun r => table (r, y))).bddAbove x)
  obtain ⟨_, _, _, _, _, _, _, hiff⟩ := attained_pure_security_levels table
  exact ⟨hlt, fun hs => hlt.ne (hiff.mpr hs)⟩

-- Continuous, nonconstant payoff. Row 1 and column 0 certify the common level of 2.
private def intervalGain : C(I × I, ℝ) :=
  ⟨fun z => (z.1 : ℝ) * (2 + z.2) + (z.2 : ℝ) ^ 2, by fun_prop⟩

example : (⨆ x, ⨅ y, intervalGain (x, y)) = 2 ∧ (⨅ y, ⨆ x, intervalGain (x, y)) = 2 := by
  obtain ⟨_, _, hrow, hcol, ⟨a, ha⟩, ⟨b, hb⟩, _, hiff⟩ := attained_pure_security_levels intervalGain
  have hr (x : I) : intervalGain (x, 0) ≤ 2 := by
    change (x : ℝ) * (2 + 0) + 0 ^ 2 ≤ 2
    linarith [x.property.2]
  have hc (y : I) : 2 ≤ intervalGain (1, y) := by
    change 2 ≤ 1 * (2 + (y : ℝ)) + (y : ℝ) ^ 2
    nlinarith [y.property.1, sq_nonneg (y : ℝ)]
  have eq := hiff.mpr ⟨1, 0, fun y _ x _ => (hr x).trans (hc y)⟩
  have ub : (⨆ x, ⨅ y, intervalGain (x, y)) ≤ 2 := by
    rw [← ha]
    exact (ciInf_le (isCompact_range (intervalGain.continuous.comp (Continuous.prodMk_right a))).bddBelow
      0).trans (hr a)
  have lb : 2 ≤ (⨅ y, ⨆ x, intervalGain (x, y)) := by
    rw [← hb]
    exact (hc b).trans (le_ciSup (isCompact_range
      (intervalGain.continuous.comp (Continuous.prodMk_left b))).bddAbove 1)
  exact ⟨le_antisymm ub (lb.trans_eq eq.symm), le_antisymm (eq.ge.trans ub) lb⟩
