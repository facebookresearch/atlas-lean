/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LieMarkovClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.Phylogenetics.LieMarkovClosure Matrix NormedSpace

-- The permutation really is a three-cycle, and one directed edge is missing.
example : cyclePermutation ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [cyclePermutation, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

example : cycleGenerator 0 1 = 1 ∧ cycleGenerator 0 2 = 0 := by
  norm_num [cycleGenerator, cyclePermutation, Matrix.one_apply]

-- A negative multiple stays on the algebraic line, but is not a stochastic rate.
example : -cycleGenerator ∉ cycleCone := by
  intro h
  obtain ⟨_, hr⟩ := (cycleModel_minimal.2.1 _).mp h
  have h₀ := hr.nonneg_of_ne (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by decide)
  norm_num [cycleGenerator, cyclePermutation, Matrix.one_apply] at h₀

-- Check the actual single-valued library logarithm, not an unspecified inverse of exp.
example : log (exp (periodTime • cycleGenerator)) =
    (-3 * periodTime / 2) • (1 - meanProjector) := by
  rw [NormedSpace.log_eq_tsum ℝ]
  exact cycle_log_hasSum.tsum_eq

-- Even convergence in the natural order cannot put the sum back on the generator line.
example : ¬ ∃ L ∈ Submodule.span ℝ cycleCone, HasSum
    (fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • (exp (periodTime • cycleGenerator) - 1) ^ n)
    L (SummationFilter.conditional ℕ) := by
  rintro ⟨L, hL, hs⟩
  have h := cycle_log_hasSum.mono_left (SummationFilter.conditional ℕ).le_atTop
  exact cycle_log_not_mem_span (hs.unique h ▸ hL)

-- The closure hypothesis accepts an ordered sum without assuming unconditional summability.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {C R : Set (Matrix ι ι ℝ)} (h : LogClosed C R)
    {M L : Matrix ι ι ℝ} (hM : M ∈ Submonoid.closure (exp '' C))
    (hL : HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • (M - 1) ^ n) L
      (SummationFilter.conditional ℕ)) : L ∈ R := by
  simpa only [one_smul] using h M hM L hL 1 zero_le_one
