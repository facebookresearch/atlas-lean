/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MoonMoser
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

open Finset SimpleGraph MetaMathlibExt

-- Exercise both small exceptions and all three residue classes using the attained bound,
-- not just the arithmetic definition.
private noncomputable abbrev counts (n : ℕ) : Set ℕ := Set.range (maxIndepSetCount (V := Fin n))

example : IsGreatest (counts 0) 1 ∧ IsGreatest (counts 1) 1 ∧ IsGreatest (counts 7) 12 ∧
    IsGreatest (counts 8) 18 ∧ IsGreatest (counts 9) 27 :=
  ⟨isGreatest_maxIndepSetCount (Fin 0), isGreatest_maxIndepSetCount (Fin 1),
    isGreatest_maxIndepSetCount (Fin 7), isGreatest_maxIndepSetCount (Fin 8),
    isGreatest_maxIndepSetCount (Fin 9)⟩

-- At ten vertices two different multipartite graphs attain the sharp 36. Their edge counts
-- distinguish them: replacing a four-vertex part with two two-vertex parts adds four edges.
private abbrev partsA : Fin 3 → ℕ := ![3, 3, 4]
private abbrev partsB : Fin 4 → ℕ := ![3, 3, 2, 2]
private abbrev graphA := completeMultipartiteGraph fun i => Fin (partsA i)
private abbrev graphB := completeMultipartiteGraph fun i => Fin (partsB i)

example : graphA.edgeFinset.card = 33 ∧ graphB.edgeFinset.card = 37 ∧
    {S | Maximal graphA.IsClique S}.ncard = 36 ∧ {S | Maximal graphB.IsClique S}.ncard = 36 ∧
    IsGreatest (Set.range fun G : SimpleGraph (Fin 10) => {S | Maximal G.IsClique S}.ncard) 36 := by
  have posA (i : Fin 3) : Nonempty (Fin (partsA i)) := ⟨⟨0, (by decide : ∀ j, 0 < partsA j) i⟩⟩
  have posB (i : Fin 4) : Nonempty (Fin (partsB i)) := ⟨⟨0, (by decide : ∀ j, 0 < partsB j) i⟩⟩
  have a := graphA.sum_degrees_eq_twice_card_edges
  have b := graphB.sum_degrees_eq_twice_card_edges
  have sa : ∑ v, graphA.degree v = 66 := by decide +kernel
  have sb : ∑ v, graphB.degree v = 74 := by decide +kernel
  refine ⟨by omega, by omega, ?_, ?_, isGreatest_maximalClique_count (Fin 10)⟩
  · rw [maximalClique_count_completeMultipartiteGraph]; decide +kernel
  · rw [maximalClique_count_completeMultipartiteGraph]; decide +kernel

-- On the three-vertex path the center alone is inclusion-maximal, even though its two
-- endpoints form a larger independent set. Such a singleton must not be discarded.
example : Maximal (pathGraph 3).IsIndepSet ({1} : Set (Fin 3)) ∧
    (pathGraph 3).IsIndepSet ({0, 2} : Set (Fin 3)) := by
  constructor
  · refine ⟨Set.pairwise_singleton .., ?_⟩
    intro S hi sub x hx
    have hc := sub (Set.mem_singleton 1)
    by_contra notOne
    have ne : x ≠ 1 := notOne
    have adj := (by decide +kernel : ∀ x : Fin 3, x ≠ 1 → (pathGraph 3).Adj x 1) x ne
    exact hi hx hc ne adj
  · simp only [isIndepSet_iff, Set.Pairwise, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
