/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.PortfolioCompression
import Mathlib.Tactic.NormNum

open Domains.Economics.Finance.FinancialNetwork.PortfolioCompression

noncomputable section

private def book : Network (Fin 3) where
  X i j := if i = j then 0 else 2
  diag _ := by simp
  nonneg i j := by split <;> norm_num

private def pair : Cycle book 2 where
  node := ⟨fun t => t.castLE (by decide), by decide⟩
  link t := by
    have h : ∀ j : Fin 2, (j.castLE (by decide) : Fin 3) ≠
        (finRotate 2 j).castLE (by decide) := by decide
    change 0 < (if (t.castLE (by decide) : Fin 3) =
      (finRotate 2 t).castLE (by decide) then (0 : ℝ) else 2)
    norm_num [h]

private def full : Set.Ioc 0 pair.capacity := ⟨pair.capacity, pair.capacity_pos, le_rfl⟩

-- The maximum admissible compression exhausts the debt from node 0 to node 1.
example : (pair.compressed full).X 0 1 = 0 := by
  classical
  have edge : pair.HasEdge 0 1 := ⟨0, rfl, by decide⟩
  have cap : pair.capacity = 2 := by
    apply le_antisymm
    · apply (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans
      norm_num [pair, book, finRotate_apply]
    · rw [Cycle.capacity, Finset.le_inf'_iff]
      intro t _
      have h := pair.link t
      change 0 < book.X _ _ at h
      unfold book at h ⊢
      simp only at h ⊢
      split <;> grind
  change book.X 0 1 - (if pair.HasEdge 0 1 then pair.capacity else 0) = 0
  rw [ite_eq_left edge, cap]
  norm_num [book]

-- The third institution lies outside the cycle.
example : (pair.compressed full).claims 2 = book.claims 2 := by
  have h : (2 : Fin 3) ∉ Set.range pair.node := by
    rw [Set.mem_range]
    decide
  simpa [Cycle.dropAt, h] using (pair.conservation full 2).2.1

example : (0 : ℝ) * clipped.value ((3 + 0) / 0) = 0 := by
  rw [clipped_payment 3 0 le_rfl]
  norm_num
