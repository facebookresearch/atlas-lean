/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149

/-!
# Tests for `MathlibExt.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149`

The resolved statement, its instances at `α = 1/2` and `α = 3/2`, and a boundary test showing
that the hypothesis that `α` is not an integer cannot be dropped.
-/

namespace MathlibExtTest.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149

open MathlibExt.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149Wanted

/-- The resolved statement. -/
example : coprimeFloorPowerDensity := coprimeFloorPowerDensity_holds

/-- `α = 1/2`: the `n ≥ 1` coprime to `⌊√n⌋` have natural density `6/π²`. -/
example : {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊}.HasDensity (6 / Real.pi ^ 2) :=
  coprimeFloorPowerDensity_holds (1 / 2) (by norm_num) (by
    rintro ⟨m, hm⟩
    have h : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; rw [hm]; norm_num
    have : 2 * m = 1 := by exact_mod_cast h
    omega)

/-- `α = 3/2`: the `n ≥ 1` coprime to `⌊n^(3/2)⌋` have natural density `6/π²`. -/
example : {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊}.HasDensity (6 / Real.pi ^ 2) :=
  coprimeFloorPowerDensity_holds (3 / 2) (by norm_num) (by
    rintro ⟨m, hm⟩
    have h : ((2 * m : ℤ) : ℝ) = 3 := by push_cast; rw [hm]; norm_num
    have : 2 * m = 3 := by exact_mod_cast h
    omega)

/-- Boundary test: at the integer `α = 1` only `n = 1` qualifies, so the density is `0`, not
`6/π²`. -/
example : ¬{n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ (1 : ℝ)⌋₊}.HasDensity (6 / Real.pi ^ 2) := by
  intro h
  have hset : {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ (1 : ℝ)⌋₊} = {1} := by
    ext n
    simp only [Real.rpow_one, Nat.floor_natCast, Nat.coprime_self, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    omega
  rw [hset] at h
  have h0 := Nat.hasDensity_zero_of_finite (Set.finite_singleton 1)
  have := tendsto_nhds_unique h h0
  have : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  linarith

end MathlibExtTest.NumberTheory.CoprimeFloorPowerDensityErdosProblem1149
