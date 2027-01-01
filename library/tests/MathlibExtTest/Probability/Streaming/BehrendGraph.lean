/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Streaming.BehrendGraph

/-! Tests for the induced matchings, including empty steps and modular wraparound. -/

open SimpleGraph SimpleGraph.BehrendGraph Finset

/-- Empty steps still give a partition into induced matchings, but not positive rank. -/
example (N : ℕ) (x : Part N) :
    (matching ∅ x).IsInduced ∧ (matching ∅ x).edgeSet = ∅ ∧
    (bipartite N ∅).edgeSet = ∅ ∧ ¬ (bipartite N ∅).IsRuzsaSzemeredi 0 (2 * N + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hm, _, hu, _⟩ :=
    dense_graphs.1 N ∅ (empty_subset _) (by simp)
  have hzero (y : Part N) : (matching ∅ y).edgeSet = ∅ := by simpa using (hm y).1
  exact ⟨(hm x).2.2.1, hzero x, by rw [← hu]; simp [hzero], fun h ↦ (lt_irrefl 0) h.1⟩

/-- At modulus five the two steps give ten triples and five induced matchings of size two.
The step from residue four wraps around to zero. -/
example : (tripartite 2 {1, 2}).edgeSet.ncard = 30 ∧
    (bipartite 2 {1, 2}).IsRuzsaSzemeredi 2 5 ∧
    (matching {1, 2} (3 : Part 2)).Adj (.inl 4) (.inr 0) := by
  have hf : ThreeAPFree (({1, 2} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc he
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb hc
    omega
  obtain ⟨_, _, _, _, _, hc, _, _, _, hm, _, _, hrs⟩ :=
    dense_graphs.1 2 {1, 2} (by decide) hf
  refine ⟨by simpa using hc, by simpa using hrs (by simp), ?_⟩
  rw [← Subgraph.mem_edgeSet, (hm 3).1]
  exact ⟨1, by simp, by decide⟩
