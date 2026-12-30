/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Poset.PartitionIntervalMobius

open Finset IncidenceAlgebra

attribute [local instance] Fintype.toLocallyFiniteOrder

private def fine : Finpartition (range 6) where
  parts := {{0, 1}, {2}, {3}, {4}, {5}}
  supIndep := by rw [supIndep_iff_disjoint_erase]; decide
  sup_parts := by decide
  bot_notMem := by decide

private def coarse : Finpartition (range 6) where
  parts := {{0, 1, 2}, {3, 4, 5}}
  supIndep := by rw [supIndep_iff_disjoint_erase]; decide
  sup_parts := by decide
  bot_notMem := by decide

-- The coarse blocks have equal sizes but contain two and three fine blocks respectively.
open Classical in
example : mu ℤ fine coarse = -2 := by
  have h : fine ≤ coarse := by
    change ∀ A ∈ fine.parts, ∃ B ∈ coarse.parts, A ⊆ B
    decide
  rw [Finpartition.mu_eq_prod_of_le h]
  decide

open Classical in
example : mu ℤ (⊥ : Finpartition (∅ : Finset ℕ)) ⊤ = 1 := by
  rw [Finpartition.mu_eq_prod_of_le bot_le]
  decide
