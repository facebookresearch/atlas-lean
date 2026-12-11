/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.RandomGamesCorrelatedEquilibria

open EvolutionaryGame EvolutionaryGame.CorrelatedPayoffs

example (a b t : ℝ) : replicatorPoly 1 ![a, b] t = a + b * t := by
  simp [replicatorPoly, Fin.sum_univ_two]

example (r x y : ℝ) : gameKernel 1 r x y = 1 + r * x + r * y + x * y := by
  simp [gameKernel, Finset.sum_range_succ]
  ring

example (x y : ℝ) : gameKernel 2 0 x y = 1 + 4 * (x * y) + (x * y) ^ 2 := by
  norm_num [gameKernel, Finset.sum_range_succ, Nat.choose]

example (n : ℕ) (x y : ℝ) : gameKernel n 1 x y = (1 + x) ^ n * (1 + y) ^ n := by
  simp [gameKernel]

open MeasureTheory in
example : (∫ b, (internalCount 1 (fun i ↦ b i) : ℝ) ∂payoffLaw 1 0) = 1 / 2 := by
  rw [expected_internalCount_two_players (r := 0) ⟨le_rfl, zero_le_one⟩, Real.arccos_zero]
  field_simp [Real.pi_ne_zero]

example : internalCount 2 ![1, -1, 1] = 1 := by
  have hP (y : ℝ) : replicatorPoly 2 ![1, -1, 1] y = (y - 1) ^ 2 := by
    unfold replicatorPoly
    change (∑ k : Fin 3, (Nat.choose 2 k : ℝ) * ![1, -1, 1] k * y ^ (k : ℕ)) = _
    rw [Fin.sum_univ_three]
    norm_num [Nat.choose]
    ring
  have hs : {y : ℝ | 0 < y ∧ replicatorPoly 2 ![1, -1, 1] y = 0} = {1} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨And.right, fun h ↦ ⟨h ▸ zero_lt_one, h⟩⟩
  simp [internalCount, hs]

example : stableInternalCount 1 ![1, -1] = 1 ∧ stableInternalCount 1 ![-1, 1] = 0 := by
  have hp : replicatorPoly 1 ![1, -1] = fun t ↦ 1 - t := by
    funext t
    simp [replicatorPoly, Fin.sum_univ_two, sub_eq_add_neg]
  have hq : replicatorPoly 1 ![-1, 1] = fun t ↦ -1 + t := by
    funext t
    simp [replicatorPoly, Fin.sum_univ_two]
  have hs : {y : ℝ | 0 < y ∧ 1 - y = 0 ∧ deriv (fun t : ℝ ↦ 1 - t) y < 0} = {1} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, deriv_const_sub_id, sub_eq_zero]
    constructor <;> intro h <;> grind
  have hu : {y : ℝ | 0 < y ∧ -1 + y = 0 ∧ deriv (fun t : ℝ ↦ -1 + t) y < 0} = ∅ := by
    ext y
    norm_num [deriv_const_add_id]
  simp only [stableInternalCount, hp, hq]
  rw [hs, hu]
  simp
