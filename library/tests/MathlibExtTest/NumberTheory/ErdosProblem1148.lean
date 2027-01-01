/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.NumberTheory.ErdosProblem1148
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.ErdosProblem1148Wanted

example : ∀ᶠ n : ℕ in Filter.atTop, ∃ x y z : ℕ, x ^ 2 + y ^ 2 = n + z ^ 2 ∧
    max (max (x ^ 2) (y ^ 2)) (z ^ 2) ≤ n := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    show ∀ᶠ n : ℕ in Filter.atTop, Erdos1148Prop n from eventualRepresentation_holds]
      with n hn h
  obtain ⟨x, y, z, he, hx, hy, hz⟩ := h
  exact ⟨x, y, z, by omega, max_le (max_le hx hy) hz⟩

example : ¬Erdos1148Prop 3 := by
  rintro ⟨x, y, z, he, hx, hy, hz⟩
  have small (a : ℕ) (ha : a ^ 2 ≤ 3) : a ^ 2 ≤ 1 := by
    by_cases h : a ≤ 1
    · exact Nat.pow_le_pow_left h 2
    · nlinarith
  have hx' := small x hx
  have hy' := small y hy
  omega
