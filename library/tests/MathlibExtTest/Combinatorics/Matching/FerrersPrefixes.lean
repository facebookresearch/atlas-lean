/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.FerrersPrefixes
import Mathlib.Data.Fin.VecNotation

/-! Repeated and empty rows, a nonterminal minimum cut, opposite empty sides, and a failure
without the nesting hypothesis. -/

namespace MathlibExt.Combinatorics.Matching.Ferrers.Tests

local notation "ferrersGraph " N:max => SimpleGraph.Plummer.graph (fun i r => r ∈ N i)

private def rows : Fin 5 → Finset (Fin 5) :=
  ![∅, {0}, {0}, {0, 1, 2, 3}, {0, 1, 2, 3}]

private theorem nested : Monotone rows := by
  change ∀ i j : Fin 5, i ≤ j → rows i ⊆ rows j
  decide

example : matchingNum (ferrersGraph rows) = 3 := by
  rw [matchingNum_eq_minCutCost rows nested]; decide

-- The minimum cuts off the first three rows. Two remaining row labels and column 0
-- cover every edge; column 4 is isolated. Neither all rows nor all used columns is optimal.
example : prefixCover rows 3 = {Sum.inl 3, Sum.inl 4, Sum.inr 0} ∧
    (∀ p, cutCost rows p = 3 ↔ p = 3) := by decide

example : (∃ M : (ferrersGraph rows).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = 3) ∧
    ¬ ∃ M : (ferrersGraph rows).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = 4 := by
  rw [exists_matching_card_iff rows nested, exists_matching_card_iff rows nested]; decide

-- Rows 2, 3, 4 match to columns 0, 1, 2. The preceding prefix cover certifies that
-- these specific three edges are optimal, not just feasible.
private def lastRows : Fin 3 ↪ Fin 5 :=
  ⟨![2, 3, 4], by decide⟩
private def usedColumns : Fin 3 ↪ Fin 5 :=
  ⟨![0, 1, 2], by decide⟩

example : ∃ M : (ferrersGraph rows).Subgraph, IsMaximumMatching (ferrersGraph rows) M ∧
    M.edgeSet = Set.range (fun j => s(Sum.inl (lastRows j), Sum.inr (usedColumns j))) := by
  obtain ⟨M, hm, size, edges⟩ := exists_matching_of_paired_embeddings (ferrersGraph rows)
    lastRows usedColumns (by decide : ∀ j, usedColumns j ∈ rows (lastRows j))
  refine ⟨M, ⟨hm, fun L hl => ?_⟩, edges⟩
  have le := ncard_le_matchingNum hl
  rwa [matchingNum_eq_minCutCost rows nested, show minCutCost rows = 3 by decide, ← size] at le

-- No rows gives one cut of cost zero; with no columns a nonempty set of rows can still
-- have a maximum matching of size zero.
example (N : Fin 0 → Finset (Fin 2)) : matchingNum (ferrersGraph N) = 0 := by
  have eq : N = (fun _ : Fin 0 => (∅ : Finset (Fin 2))) := funext fun i => Fin.elim0 i
  rw [eq, matchingNum_eq_minCutCost _ (fun ⦃_ _⦄ _ => le_rfl)]; decide

example : matchingNum (ferrersGraph (fun _ : Fin 3 => (∅ : Finset (Fin 0)))) = 0 := by
  rw [matchingNum_eq_minCutCost _ (fun ⦃_ _⦄ _ => le_rfl)]; decide

-- The prefix formula would give 1 for three disjoint singleton neighborhoods. In fact
-- the diagonal edges give a matching of size 3, so mere ordering by row size is not enough.
private def diagonal (i : Fin 3) : Finset (Fin 3) := {i}

example : minCutCost diagonal = 1 ∧ 3 ≤ matchingNum (ferrersGraph diagonal) := by
  have e : ∀ i : Fin 3, (ferrersGraph diagonal).Adj (Sum.inl i) (Sum.inr i) := fun i =>
    Finset.mem_singleton_self i
  obtain ⟨M, hm, hcard, _⟩ := exists_matching_of_paired_embeddings (ferrersGraph diagonal)
    (Function.Embedding.refl (Fin 3)) (Function.Embedding.refl (Fin 3)) e
  have l := ncard_le_matchingNum hm
  rw [hcard] at l
  exact ⟨by decide, l⟩

end MathlibExt.Combinatorics.Matching.Ferrers.Tests
