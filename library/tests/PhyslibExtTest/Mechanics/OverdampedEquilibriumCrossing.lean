/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.OverdampedEquilibriumCrossing
import Mathlib.Tactic.NormNum

/-!
# Checks for overdamped motion

## i. The roots −1 and −3

Take unit mass, damping coefficient four and stiffness three.
-/

open PhyslibExt.Mechanics.OscillatorResponse Filter Topology Real

-- The all-time bound also detects an isolated zero before the initial time.
example : {t : ℝ | exp 2 * exp (-t) - exp (-3 * t) = 0} = {-1} := by
  have h := (overdamped_equilibrium_crossing_all_time (m := 1) (c := 4) (k := 3)
    (C₁ := exp 2) (C₂ := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (exp_ne_zero _))).1
  norm_num [atlasDamping, sub_eq_add_neg] at h ⊢
  apply h.eq_singleton_of_mem
  norm_num [← exp_add]

-- Equal and opposite coefficients attain the bound, with the unique zero at time zero.
example : {t : ℝ | 0 ≤ t ∧ exp (-t) - exp (-3 * t) = 0} = {0} := by
  have h := (overdamped_equilibrium_crossing (m := 1) (c := 4) (k := 3) (C₁ := 1) (C₂ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl one_ne_zero)).1
  norm_num [atlasDamping, sub_eq_add_neg] at h ⊢
  exact h.eq_singleton_of_mem (by simp)

-- A single nonzero fast mode still decays.
example : Tendsto (fun t : ℝ ↦ exp (-3 * t)) atTop (𝓝 0) := by
  have h := (overdamped_equilibrium_crossing (m := 1) (c := 4) (k := 3) (C₁ := 0) (C₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr one_ne_zero)).2
  norm_num [atlasDamping] at h ⊢
  exact h
