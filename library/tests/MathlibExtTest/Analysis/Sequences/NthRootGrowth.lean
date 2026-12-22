/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.NthRootGrowth
import Mathlib.Topology.Algebra.Order.Floor

/-! # Nth roots under a finite perturbation and at the exponential boundary -/

open Filter Topology Set Real

namespace NthRootGrowthTest

private def altered (n : ℕ) : ℝ := if n = 0 then 0 else n.factorial

private lemma altered_pos : ∀ᶠ n in atTop, 0 < altered n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [altered, hn.ne', Nat.factorial_pos]

-- Eventual positivity suffices even though the first term vanishes.
private lemma roots_escape : Tendsto (fun n : ℕ ↦ altered n ^ (n : ℝ)⁻¹) atTop atTop := by
  apply (tendsto_nth_root_atTop_iff_pow_div_tendsto_zero altered_pos).mpr
  intro C _
  apply (FloorSemiring.tendsto_pow_div_factorial_atTop C).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [altered, hn.ne']

example : Tendsto (fun n : ℕ ↦ (5 : ℝ) ^ n / altered n) atTop (𝓝 0) :=
  (tendsto_nth_root_atTop_iff_pow_div_tendsto_zero altered_pos).mp roots_escape 5 (by norm_num)

-- A fixed geometric sequence fails its own test: the quotient is identically one.
example : ¬ Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n) ^ (n : ℝ)⁻¹) atTop atTop := by
  intro h
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (2 : ℝ) ^ n := .of_forall fun n ↦ by positivity
  have hq := (tendsto_nth_root_atTop_iff_pow_div_tendsto_zero hp).mp h 2 (by norm_num)
  simp at hq

example : ∃ n : ℕ, 100 < ((n + 1).factorial : ℝ) ^ ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨x, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp not_bddAbove_factorial_nth_roots 100
  exact ⟨n, hn⟩

-- Eventually the factorial roots exceed the quadratic roots by crossing opposite sides of 2.
example : ∀ᶠ n : ℕ in atTop,
    ((n : ℝ) ^ 2 + 1) ^ (n : ℝ)⁻¹ < (n.factorial : ℝ) ^ (n : ℝ)⁻¹ := by
  filter_upwards [tendsto_nth_root_sq_add_one.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    tendsto_factorial_nth_root_atTop.eventually_ge_atTop 2] with n h₁ h₂
  exact h₁.trans_le h₂

end NthRootGrowthTest
