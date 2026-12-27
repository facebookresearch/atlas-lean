/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QuadraticUpdateBudget
import Mathlib.Tactic

open MathlibExt.GameTheory.QuadraticUpdateBudget

example : gain (1 / 2) (3 / 4) false = -5 / 16 := by norm_num [gain]

/-- At budget `B = 0`, the only feasible report is the starting probability `p`. -/
example (p r : ℝ) (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (q : ℝ)
    (hq : q ∈ Set.Icc 0 1 ∧ ∀ y, -(0 : ℝ) ≤ gain p q y) : q = p := by
  have h := (best p r 0 hp hr le_rfl).1 q
  have hmem := h.mp hq
  have h1 : Real.sqrt ((1 - p) ^ 2 + 0) = 1 - p := by
    rw [add_zero, Real.sqrt_sq (sub_nonneg.mpr hp.2)]
  have h2 : Real.sqrt (p ^ 2 + 0) = p := by
    rw [add_zero, Real.sqrt_sq hp.1]
  rw [h1, h2] at hmem
  have hL : max (0 : ℝ) (1 - (1 - p)) = p := by
    rw [sub_sub_cancel, max_eq_right hp.1]
  have hH : min (1 : ℝ) p = p := min_eq_right hp.2
  rw [hL, hH] at hmem
  exact le_antisymm hmem.2 hmem.1

/-- Endpoint belief `r = 1` from `p = 1/2` is feasible iff `B ≥ 3/4`. -/
example (B : ℝ) (hB : 0 ≤ B) :
    ((1 : ℝ) ∈ Set.Icc 0 1 ∧ ∀ y, -B ≤ gain (1 / 2) 1 y) ↔ (3 / 4 : ℝ) ≤ B := by
  have h := (best (1 / 2) 1 B (by norm_num) (by norm_num) hB).2.2.2.1
  have hmax : max ((1 : ℝ) ^ 2 - (1 / 2) ^ 2) ((1 - 1) ^ 2 - (1 - 1 / 2) ^ 2) = 3 / 4 := by
    norm_num
  rwa [hmax] at h
