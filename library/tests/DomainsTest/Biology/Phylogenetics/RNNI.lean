/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RNNI

/-! # Four-leaf tests for ranked nearest neighbour interchange -/

open Domains.Biology.Phylogenetics.RNNI
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped NNReal

namespace DomainsTest.Biology.Phylogenetics.RNNI

-- The usual history count applies directly to the vertex type.
example (n : ℕ) : Fintype.card (RankedHistory (n + 1)) * 2 ^ n =
    (n + 1).factorial * n.factorial := card_rankedHistory_mul_two_pow (n + 1)

-- Choose the first two pairs of positions; the final pair is forced.
private def four (p : LineagePair 4) (q : LineagePair 3) : RankedHistory 4
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => q
  | ⟨2, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)

private def balanced := four ⟨{0, 1}, by decide⟩ ⟨{1, 2}, by decide⟩
private def swapped := four ⟨{2, 3}, by decide⟩ ⟨{0, 1}, by decide⟩
private def comb := four ⟨{0, 1}, by decide⟩ ⟨{0, 1}, by decide⟩
private def otherComb := four ⟨{1, 2}, by decide⟩ ⟨{0, 1}, by decide⟩

example : clusters balanced 0 = {0, 1} ∧ clusters balanced 1 = {2, 3} ∧
    clusters balanced 2 = Finset.univ := by decide +kernel

-- The cherries exchange ranks but keep their leaf sets.
example : (graph 3).Adj balanced swapped ∧ RankMove swapped balanced ∧
    ¬NNIMove balanced swapped := by decide +kernel

-- Contracting at the root or one level below it gives different interchange edges.
example : NNIMove balanced comb ∧ NNIMove comb otherComb ∧ ¬RankMove comb balanced ∧
    ¬(graph 3).Adj swapped comb := by decide +kernel

example (ρ : ℝ≥0) : weight ρ s(balanced, swapped) = ρ ∧ weight ρ s(balanced, comb) = 1 :=
  ⟨RankMove.weight_eq (by decide +kernel) ρ, NNIMove.weight_eq (by decide +kernel) ρ⟩

example : balanced ≠ swapped ∧ distance 0 balanced swapped = 0 := by
  have h : RankMove balanced swapped := by decide +kernel
  have ha : (graph 3).Adj balanced swapped := Or.inl h
  refine ⟨ha.ne, nonpos_iff_eq_zero.mp ?_⟩
  simpa [distance, h.weight_eq] using SimpleGraph.weightedDist_le_walk (weight 0) ha.toWalk

-- One leaf means an empty cluster sequence and no moves.
example (T R : RankedHistory 1) : T = R ∧ ¬(graph 0).Adj T R := by
  have e : T = R := clusters_injective 0 (funext fun i => Fin.elim0 i)
  exact ⟨e, fun h => h.ne e⟩

end DomainsTest.Biology.Phylogenetics.RNNI
