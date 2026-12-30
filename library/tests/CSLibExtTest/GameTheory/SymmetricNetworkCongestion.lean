/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.SymmetricNetworkCongestion
import CSLibExt.GameTheory.SymmetricNetworkCongestion.Internal.FlowAlgorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for symmetric network congestion games

The algorithm on small networks, with an instance where the second player's walk undoes part of the
first one; accepted and rejected inputs; and an expanded flow that is not of minimum cost.
-/

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.GameTheory.SymmetricNetworkCongestion
open MathlibExt.GameTheory.SymmetricNetworkCongestion.Internal

namespace SymmetricNetworkCongestionTests

/-! ### The algorithm -/

-- Two parallel arcs with delays `1, 3` and `2, 2`: the two players split.
example : compute 0 1 [true, true] [(0, 1, [(1, 1), (3, 1)]), (0, 1, [(2, 1), (2, 1)])] =
    ([1, 0, 1, 0], [[1], [0]]) := by decide +kernel

-- With delays `1, 1` on the first arc they share it.
example : compute 0 1 [true, true] [(0, 1, [(1, 1), (1, 1)]), (0, 1, [(2, 1), (2, 1)])] =
    ([1, 1, 0, 0], [[0], [0]]) := by decide +kernel

-- Without players there is nothing to route.
example : compute 0 1 [] [(0, 1, []), (0, 1, [])] = ([], []) := by decide +kernel

-- A diamond with a free arc across: one player crosses, at cost `1 + 0 + 1`.
example : compute 0 3 [true] [(0, 1, [(1, 1)]), (0, 2, [(5, 2)]), (1, 2, [(0, 1)]),
    (1, 3, [(7, 3)]), (2, 3, [(1, 1)])] = ([1, 0, 1, 0, 1], [[0, 2, 4]]) := by decide +kernel

-- With a second player the outer arcs become expensive, and the unit on the crossing arc is
-- sent back.
example : compute 0 3 [true, true] [(0, 1, [(1, 1), (9, 1)]), (0, 2, [(5, 2), (9, 1)]),
    (1, 2, [(0, 1), (0, 1)]), (1, 3, [(7, 3), (9, 1)]), (2, 3, [(1, 1), (9, 1)])] =
    ([1, 0, 1, 0, 0, 0, 1, 0, 1, 0], [[1, 4], [0, 3]]) := by decide +kernel

-- Loops and arcs back to the source at no cost are not used.
example : compute 0 1 [true] [(0, 0, [(0, 1)]), (1, 0, [(0, 1)]), (0, 1, [(1, 2)])] =
    ([0, 0, 1], [[2]]) := by decide +kernel

/-! ### Accepted and rejected inputs -/

def parallelArcs : Input :=
  (1, 0, 1, [true, true], [(0, 1, [(1, 1), (3, 1)]), (0, 1, [(2, 1), (2, 1)])])

theorem wellFormed_parallelArcs : parallelArcs.WellFormed := by
  refine ⟨by decide, by decide, by decide, fun e => ⟨?_, ?_, ?_, ?_, fun i j hij => ?_⟩⟩
  any_goals revert e; decide
  have h : ∀ e : parallelArcs.Edge, parallelArcs.delay e 1 ≤ parallelArcs.delay e 2 := by
    intro e
    fin_cases e <;> norm_num [Input.delay, parallelArcs, Input.playerCount]
  have hdelay : ∀ i, parallelArcs.delay e i = parallelArcs.delay e (if i ≤ 1 then 1 else 2) := by
    intro i
    have hk : parallelArcs.playerCount = 2 := rfl
    rw [Input.delay, Input.delay, hk]
    split_ifs with hi
    · rw [show min (i - 1) (2 - 1) = min (1 - 1) (2 - 1) by omega]
    · rw [show min (i - 1) (2 - 1) = min (2 - 1) (2 - 1) by omega]
  rw [hdelay i, hdelay j]
  split_ifs
  · exact le_rfl
  · exact h e
  · omega
  · exact le_rfl

-- The theorem applies: the profile it computes is a pure Nash equilibrium.
example : ∃ p, MathlibExt.GameTheory.PotentialGame.IsPureNash parallelArcs.game.cost p := by
  obtain ⟨_, -, h⟩ := exists_polyTime_minimumFlow_pureNash
  obtain ⟨_, p, -, -, -, -, -, -, hp⟩ := h _ wellFormed_parallelArcs
    ⟨⟨[(0 : Fin 2)], walk_singleton rfl rfl, by decide⟩⟩
  exact ⟨p, hp⟩

-- Sending both units over the first arc costs `1 + 3`; one unit on each arc costs `1 + 2`.
example : ¬parallelArcs.IsMinimumFlow fun a => if a.1.val = 0 then 1 else 0 := by
  intro h
  have hsplit : parallelArcs.IsExpandedFlow fun a => if a.2.val = 0 then 1 else 0 := by
    refine ⟨⟨fun a => Nat.cast_nonneg _, fun a => ?_, fun v hs ht => ?_⟩, ?_⟩
    · dsimp only
      split_ifs <;> simp
    · have : ∀ v : parallelArcs.Vertex, v = parallelArcs.source ∨ v = parallelArcs.sink := by decide
      exact absurd (this v) (by simp [hs, ht])
    · have htail : ∀ e, parallelArcs.tail e = parallelArcs.source := by decide
      have hhead : ∀ e, parallelArcs.head e ≠ parallelArcs.source := by decide
      simp only [incidence_mulVec, Finset.sum_filter, htail, hhead, ↓reduceIte,
        Finset.sum_const_zero, zero_sub, neg_neg, Fintype.sum_prod_type]
      change ∑ e : Fin 2, ∑ j : Fin 2, _ = ((2 : ℕ) : ℝ)
      norm_num [Fin.sum_univ_two]
  have h' := h.2 _ hsplit
  have h₁ : parallelArcs.delay (0 : Fin 2) 2 = 3 := by decide +kernel
  have h₂ : parallelArcs.delay (1 : Fin 2) 1 = 2 := by decide +kernel
  simp only [Input.flowCost, Fintype.sum_prod_type] at h'
  change ∑ e : Fin 2, ∑ j : Fin 2, _ ≤ ∑ e : Fin 2, ∑ j : Fin 2, _ at h'
  norm_num [Fin.sum_univ_two, h₁, h₂] at h'

-- Equal terminals, a table of the wrong length, a zero denominator and decreasing delays.
example : ¬Input.WellFormed (1, 0, 0, [true], [(0, 1, [(1, 1)])]) := fun h => h.2.2.1 rfl

example : ¬Input.WellFormed (1, 0, 1, [true, true], [(0, 1, [(1, 1)])]) := fun h =>
  absurd (h.2.2.2 ⟨0, by decide⟩).2.2.1 (by decide)

example : ¬Input.WellFormed (1, 0, 1, [true], [(0, 1, [(1, 0)])]) := fun h =>
  absurd ((h.2.2.2 ⟨0, by decide⟩).2.2.2.1 (1, 0) (by decide)) (by decide)

example : ¬Input.WellFormed (1, 0, 1, [true, true], [(0, 1, [(3, 1), (1, 1)])]) := fun h => by
  have := (h.2.2.2 ⟨0, by decide⟩).2.2.2.2 (show 1 ≤ 2 by decide)
  norm_num [Input.delay, Input.playerCount] at this

end SymmetricNetworkCongestionTests
