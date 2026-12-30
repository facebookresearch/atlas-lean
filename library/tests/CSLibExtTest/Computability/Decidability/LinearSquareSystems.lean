/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.LinearSquareSystems
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Tests for linear and squaring systems over the natural numbers -/

namespace CSLibExtTest.Computability.Decidability.LinearSquareSystems

open Cslib.Decidability.LinearSquareSystems

-- The empty system has a solution.
example : HasSolution [] := ⟨fun _ => 0, by simp⟩

-- The empty linear equation `0 = b` has a solution only for `b = 0`.
example (b : ℤ) : HasSolution [.inl ([], b)] ↔ b = 0 := by
  simp [HasSolution, eq_comm]

-- `x₀ = x₁²` and `x₀ - 6 x₁ = -9` have the solution `x₀ = 9`, `x₁ = 3`.
example : HasSolution [.inr (0, 1), .inl ([(1, 0), (-6, 1)], -9)] :=
  ⟨fun i => if i = 0 then 9 else 3, by simp⟩

-- One assignment must satisfy both equations: `x₀ = 2` and `x₀ = x₁²` have no common solution.
example : ¬ HasSolution [.inl ([(1, 0)], 2), .inr (0, 1)] := by
  rintro ⟨v, hv⟩
  simp only [List.forall_mem_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_mul, add_zero] at hv
  obtain ⟨h0, h1, -⟩ := hv
  have h2 : v 1 ^ 2 = 2 := by omega
  have h3 : v 1 < 2 := by by_contra h; nlinarith
  interval_cases v 1 <;> omega

-- The variables range over the natural numbers: `x₀ + x₁ = -1` has no solution.
example : ¬ HasSolution [.inl ([(1, 0), (1, 1)], -1)] := by
  rintro ⟨v, hv⟩
  simp only [List.forall_mem_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_mul, add_zero] at hv
  omega

end CSLibExtTest.Computability.Decidability.LinearSquareSystems
