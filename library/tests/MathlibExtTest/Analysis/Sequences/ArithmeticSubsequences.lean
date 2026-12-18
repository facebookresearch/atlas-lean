/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.ArithmeticSubsequences
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Parity, square sampling, and the common multiples witnessing the triple test -/

open Filter Topology

namespace ArithmeticSubsequencesTest

private noncomputable def x (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma x_zero : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private def squareIndex (k : ℕ) := (k + 1) ^ 2 - 1
private lemma cofinal_sq : Tendsto squareIndex atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  have hk : k + 1 ≤ (k + 1) ^ 2 := by simpa only [pow_two, Nat.succ_eq_add_one] using
    (Nat.le_mul_of_pos_left (k + 1) (Nat.succ_pos k))
  change k ≤ (k + 1) ^ 2 - 1
  omega

private noncomputable def inter (n : ℕ) :=
  if Even n then x (n / 2) else x (squareIndex (n / 2))
private lemma ev (k : ℕ) : inter (2 * k) = x k := by simp [inter]
private lemma od (k : ℕ) : inter (2 * k + 1) = x (squareIndex k) := by
  simp [inter, show (2 * k + 1) / 2 = k by omega]

-- Inserting the terms with one-based square indices preserves the limit in both directions.
example : Tendsto inter atTop (𝓝 0) :=
  (tendsto_interleaved_sample_iff squareIndex cofinal_sq ev od _).mpr x_zero

example {a : ℝ} (h : Tendsto inter atTop (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique ((tendsto_interleaved_sample_iff squareIndex cofinal_sq ev od _).mp h) x_zero

-- The two halves of the nonconstant interleaving are checked separately and reassembled.
example : Tendsto inter atTop (𝓝 0) := by
  apply (tendsto_iff_even_and_odd _ _).mpr
  simp only [ev, od]
  exact ⟨x_zero, x_zero.comp cofinal_sq⟩

example : Tendsto (fun k : ℕ ↦ x (2 * k + 1)) atTop (𝓝 0) :=
  ((tendsto_iff_even_and_odd _ _).mp x_zero).2

-- Different parity limits preclude a limit along the multiples of three.
private def alternating (n : ℕ) : ℝ := if Even n then 0 else 1

example : ¬ ∃ c : ℝ, Tendsto (fun k ↦ alternating (3 * k)) atTop (𝓝 c) := by
  rintro ⟨c, hc⟩
  have he : Tendsto (fun k ↦ alternating (2 * k)) atTop (𝓝 0) := by simp [alternating]
  have ho : Tendsto (fun k ↦ alternating (2 * k + 1)) atTop (𝓝 1) := by simp [alternating]
  obtain ⟨h₀, h₁, _⟩ := tendsto_of_even_odd_and_triples he ho hc
  exact zero_ne_one (h₀.trans h₁.symm)

end ArithmeticSubsequencesTest
