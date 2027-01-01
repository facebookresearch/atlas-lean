/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.TwoBounds
import Mathlib.Tactic.NormNum

/-!
# The minimum condition and the two estimates for the least impossible start
-/

open MathlibExt.NumberTheory.EgyptianLeastStartBoundErdosProblem294Wanted
open Filter Asymptotics

example : HasSolutionFrom 2 6 := by
  refine ⟨{2, 3, 6}, by simp, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  · norm_num

example : ¬HasSolutionFrom 2 1 := by
  rintro ⟨s, hs, hb, _⟩
  exact (by decide : ¬2 ≤ 1) (hb _ hs).2

example : ∃ K : ℝ, (fun N : ℕ => (N : ℝ) / (Real.log N * Real.log (Real.log N) ^ 3 *
    Real.log (Real.log (Real.log N)) ^ K)) =O[atTop]
    fun N : ℕ => (leastStartWithoutSolution N : ℝ) :=
  leastStartWithoutSolutionBounds_holds.1

example : (fun N : ℕ => (leastStartWithoutSolution N : ℝ)) =O[atTop]
    fun N : ℕ => (N : ℝ) / Real.log N :=
  leastStartWithoutSolutionBounds_holds.2
