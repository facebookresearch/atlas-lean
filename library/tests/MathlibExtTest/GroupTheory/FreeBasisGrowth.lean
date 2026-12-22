/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeBasisGrowth
import Mathlib.Tactic.NormNum

/-! # Tests for word-ball cardinalities of free bases -/

open FreeGroupBasis

example : (ofFreeGroup (Fin 2)).toGenerators.growth 2 = 17 := by
  rw [growth_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.card_eq_fintype_card]

example : (ofFreeGroup (Fin 3)).toGenerators.growth 3 = 187 := by
  rw [growth_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.card_eq_fintype_card]

example : (ofFreeGroup (Fin 1)).toGenerators.growth 4 = 9 := by
  rw [growth_rank_one _ (by simp [Nat.card_eq_fintype_card])]

example : (ofFreeGroup (Fin 0)).toGenerators.growth 5 = 1 := by
  rw [growth_eq_sum]
  norm_num [Nat.card_eq_fintype_card]

open Filter Topology

example : ((ofFreeGroup (Fin 2)).toGenerators.growth 2 : ℝ) = 17 := by
  rw [growth_eq_geom _ (by simp [Nat.card_eq_fintype_card])]
  norm_num [Nat.card_eq_fintype_card]

example : Tendsto (fun r : ℕ ↦
    ((ofFreeGroup (Fin 1)).toGenerators.growth r : ℝ) ^ ((r : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_one, mul_one,
    show (2 : ℝ) - 1 = 1 by norm_num] using
    (ofFreeGroup (Fin 1)).tendsto_growth_root (by simp [Nat.card_eq_fintype_card])

open MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14Wanted (growthRate) in
example {k : ℕ} (P : Group.Generators (FreeGroup (Fin 2)) (Fin k)) : 1 < growthRate P :=
  ((ofFreeGroup (Fin 2)).hasExponentialGrowth (by simp [Nat.card_eq_fintype_card])).2 k P
