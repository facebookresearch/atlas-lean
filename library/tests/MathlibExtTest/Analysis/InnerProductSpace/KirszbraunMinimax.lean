/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.KirszbraunMinimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.InnerProductSpace.KirszbraunWanted

-- Identical data at repeated inputs give a singleton hull and a strictly negative optimum.
example : ∃ z : ℝ, z = 3 ∧ excess (fun _ : Bool => 1) (fun _ => 3) 0 z = -1 := by
  have h := finite_minimax (fun _ : Bool => (1 : ℝ)) (fun _ => 3) (by simp)
  obtain ⟨_, _, z, hz, _⟩ := h.2 0
  rw [Set.range_const, convexHull_singleton, Set.mem_singleton_iff] at hz
  refine ⟨z, hz, ?_⟩
  rw [hz, excess, Finset.sup'_const]
  norm_num

-- The two radius-one balls centered at zero and two touch only at one.
example : ∃ z : ℝ, z = 1 ∧ IsMinOn (excess (fun i : Bool => if i then 2 else 0)
    (fun i => if i then 2 else 0) 1) (convexHull ℝ (Set.range fun i : Bool =>
      if i then (2 : ℝ) else 0)) z := by
  let x : Bool → ℝ := fun i => if i then 2 else 0
  have h := finite_minimax x x (fun _ _ => le_rfl)
  obtain ⟨_, _, z, _, hm, _, hb⟩ := h.2 1
  refine ⟨z, ?_, hm⟩
  have h₀ := hb false
  have h₂ := hb true
  norm_num [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs, x, abs_le] at h₀ h₂
  linarith
