/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem775
import MathlibExt.GraphTheory.MaximalCliqueSizeCount
import Mathlib.Tactic.Linarith

/-!
# Tests for the clique sizes of 3-uniform hypergraphs and graphs

Check the clique sizes of the two extreme hypergraphs on three vertices, and read off the bounds
for one constant and for the extremal function of graphs.
-/

open Filter MathlibExt.Combinatorics.ErdosProblem775Wanted
open MathlibExt.GraphTheory.MaximalCliqueSizeCountErdosProblem927Wanted (maxCliqueSizeCount)

-- With no edges, the cliques are the pairs of vertices.
example : (⟨∅, by simp⟩ : ThreeUniformHypergraph (Fin 3)).cliqueSizes = {2} := by
  have h : ∀ S : Finset (Fin 3),
      Maximal (ThreeUniformHypergraph.IsCompleteSubgraph ⟨∅, by simp⟩) S ↔ S.card = 2 := by
    simp only [Maximal, ThreeUniformHypergraph.IsCompleteSubgraph, Set.mem_empty_iff_false]
    decide
  ext k
  simp only [ThreeUniformHypergraph.cliqueSizes, h]
  exact ⟨fun ⟨S, hS, hk⟩ => hk.symm.trans hS, fun hk => ⟨{0, 1}, rfl, hk.symm⟩⟩

-- With the only possible edge, all three vertices form the only clique.
example : (⟨{Finset.univ}, by simp⟩ : ThreeUniformHypergraph (Fin 3)).cliqueSizes = {3} := by
  have h : ∀ S : Finset (Fin 3),
      Maximal (ThreeUniformHypergraph.IsCompleteSubgraph ⟨{Finset.univ}, by simp⟩) S ↔
        S = Finset.univ := by
    simp only [Maximal, ThreeUniformHypergraph.IsCompleteSubgraph, Set.mem_singleton_iff]
    decide
  ext k
  simp [ThreeUniformHypergraph.cliqueSizes, h, eq_comm]

-- Large hypergraphs miss more than a thousand sizes.
example : ∀ᶠ n in atTop, ∀ H : ThreeUniformHypergraph (Fin n), H.cliqueSizes.ncard < n - 1000 := by
  have h := conjecture_holds.1
  simp only [not_exists, not_frequently, not_le] at h
  exact h 1000

-- The two bounds for graphs determine the extremal function up to a constant.
example : ∃ C : ℝ, ∀ n : ℕ, |(maxCliqueSizeCount n : ℝ) - (n - Real.logb 2 n)| ≤ C := by
  obtain ⟨-, -, ⟨C, hC⟩, D, hD⟩ := conjecture_holds
  refine ⟨max C D, fun n => abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨G, hG⟩ := hC n
    have : (G.maximalCliqueSizes.ncard : ℝ) ≤ maxCliqueSizeCount n := by
      exact_mod_cast Finset.le_sup (f := fun G : SimpleGraph (Fin n) => G.maximalCliqueSizes.ncard)
        (Finset.mem_univ G)
    linarith [le_max_left C D]
  · obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun G : SimpleGraph (Fin n) => G.maximalCliqueSizes.ncard
    have := hD n G
    rw [maxCliqueSizeCount, hG]
    linarith [le_max_right C D]
