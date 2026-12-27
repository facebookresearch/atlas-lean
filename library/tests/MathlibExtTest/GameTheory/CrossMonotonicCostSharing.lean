/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CrossMonotonicCostSharing
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Tests for cross-monotonic cost-sharing schemes

On two agents, the game `twoAgentGame` costs `1` for one agent and `3/2` for both. The scheme
`fullScheme` charges a lone agent `1` and each of two agents `3/4`: it is `1`-budget-balanced and
cross-monotonic, so the shares `(3/4, 3/4)` lie in the core, and the lone agent `0`'s share `1`
lies in the core of the game restricted to `{0}`. The scheme `halfScheme` charges every
agent `1/2`: it is `1/2`-budget-balanced and cross-monotonic, so `(1/2, 1/2)` lies in the
`1/2`-core. The scheme charging `1` alone and `2` together is not cross-monotonic.
-/

namespace MathlibExtTest.GameTheory.CrossMonotonicCostSharing

open Finset
open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore
open MathlibExt.GameTheory.CrossMonotonicCostSharing

-- The cost of a coalition of `n` agents: `0`, `1`, then `3/2`.
noncomputable def costOfSize (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else 3 / 2

noncomputable def twoAgentGame : CoopGame (Fin 2) where
  charFun S := costOfSize S.ncard
  empty := by simp [costOfSize]

theorem twoAgentGame_charFun (S : Finset (Fin 2)) :
    twoAgentGame.charFun (S : Set (Fin 2)) = costOfSize S.card := by
  simp [twoAgentGame, Set.ncard_coe_finset]

-- A scheme whose share depends only on the size of the coalition.
noncomputable def sizeScheme (f : ℕ → ℝ) : CostSharingScheme (Fin 2) where
  share S _ := f S.card

theorem sum_sizeScheme (f : ℕ → ℝ) (S : Finset (Fin 2)) :
    ∑ j : S, (sizeScheme f).share S j = S.card * f S.card := by
  simp [sizeScheme]

theorem card_le_two (S : Finset (Fin 2)) : S.card ≤ 2 := by
  simpa using S.card_le_univ

noncomputable def fullScheme : CostSharingScheme (Fin 2) :=
  sizeScheme fun n => if n = 1 then 1 else 3 / 4

theorem fullScheme_isBudgetBalanced : fullScheme.IsBudgetBalanced twoAgentGame 1 := by
  intro S
  rw [fullScheme, sum_sizeScheme, twoAgentGame_charFun]
  have h := card_le_two S
  interval_cases S.card <;> norm_num [costOfSize]

theorem fullScheme_isCrossMonotonic : fullScheme.IsCrossMonotonic := by
  intro S T hST j
  have hS : 1 ≤ S.card := Finset.card_pos.2 ⟨j, j.2⟩
  have hST' : S.card ≤ T.card := Finset.card_le_card hST
  have hT := card_le_two T
  simp only [fullScheme, sizeScheme]
  split_ifs <;> first | (exfalso; omega) | norm_num

example : IsGammaCore twoAgentGame 1 (fun _ => 3 / 4) := by
  have h := (CostSharingScheme.isGammaCore_of_isCrossMonotonic fullScheme_isBudgetBalanced
    fullScheme_isCrossMonotonic).1
  have hcard : (univ : Finset (Fin 2)).card = 2 := by simp
  simpa [fullScheme, sizeScheme, hcard] using h

-- If `γ = 1`, the shares of a subcoalition lie in the core of the game restricted to it: the lone
-- agent `0` pays its cost `1`.
example : IsGammaCore (restrict twoAgentGame {0}) 1 (fun _ => 1) := by
  have h := (CostSharingScheme.isGammaCore_of_isCrossMonotonic fullScheme_isBudgetBalanced
    fullScheme_isCrossMonotonic).2 rfl {0}
  simpa [fullScheme, sizeScheme] using h

noncomputable def halfScheme : CostSharingScheme (Fin 2) := sizeScheme fun _ => 1 / 2

theorem halfScheme_isBudgetBalanced : halfScheme.IsBudgetBalanced twoAgentGame (1 / 2) := by
  intro S
  rw [halfScheme, sum_sizeScheme, twoAgentGame_charFun]
  have h := card_le_two S
  interval_cases S.card <;> norm_num [costOfSize]

example : IsGammaCore twoAgentGame (1 / 2) (fun _ => 1 / 2) :=
  (CostSharingScheme.isGammaCore_of_isCrossMonotonic halfScheme_isBudgetBalanced
    fun _ _ _ _ => le_rfl).1

example : ¬ (sizeScheme fun n => if n = 2 then 2 else 1).IsCrossMonotonic := by
  intro h
  have := h {0} univ (subset_univ _) ⟨0, mem_singleton_self 0⟩
  norm_num [sizeScheme] at this

end MathlibExtTest.GameTheory.CrossMonotonicCostSharing
