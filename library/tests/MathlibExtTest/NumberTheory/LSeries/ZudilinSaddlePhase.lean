/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.ZudilinSaddlePhase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the saddle phase of order two -/

open Complex DerivativePhase Finset

private def params : Parameters 7 where
  length := le_rfl
  odd := ⟨3, rfl⟩
  η i := if i = 0 then 12 else if i < 4 then 4 else 5
  pos i := by split_ifs <;> decide
  ordered := by
    intro i hi j hj hij
    have hi' : i ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 8) < 1) hi)
    have hj' : j ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0 : Fin 8) < 1) hj)
    simp only [hi', hj', ite_false]
    split_ifs <;> omega
  last := by decide

/-- The endpoints of both real cuts are excluded. -/
example : (8 : ℂ) ∉ domain params ∧ (12 : ℂ) ∉ domain params := by
  norm_num [domain, params]

/-- A nonreal point with real part on a cut still admits the principal branch. -/
example : (8 : ℂ) + I ∈ domain params := by
  rw [mem_domain_iff]
  simp [mem_slitPlane_iff]

/-- The translated argument at the first index of the second block avoids the cut. -/
example (z : domain params) : z.val - 12 + 5 ∈ slitPlane := by
  simpa [params] using ((branches params z).2.1 4 (by decide)).2.1

/-- At the smallest admissible odd index, the parameters change between the two
constant sums and none of the logarithms vanish. -/
example : phase params ⟨10, by norm_num [domain, params]⟩ =
    20 * log 2 + 12 * log 6 + 20 * log 5 - 28 * log 3 - 24 * log 4 := by
  have full : Icc (1 : Fin 8) (Fin.last 7) = {1, 2, 3, 4, 5, 6, 7} := by decide
  have first : Icc (1 : Fin 8) 3 = {1, 2, 3} := by decide
  have rest : Icc (4 : Fin 8) (Fin.last 7) = {4, 5, 6, 7} := by decide
  simp only [phase, full, first, rest]
  norm_num [params, Finset.sum_insert]
  ring
