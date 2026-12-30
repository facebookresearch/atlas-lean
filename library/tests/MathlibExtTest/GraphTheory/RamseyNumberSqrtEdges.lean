/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RamseyNumberSqrtEdges
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # The square-root edge bound on the empty graph and on stars -/

open MathlibExt.GraphTheory.RamseyNumberSqrtEdgesErdosProblem546Wanted SimpleGraph

-- The no-isolates condition is vacuous, and the right side is 1, independently of C.
example : (diagonalGraphRamsey (⊥ : SimpleGraph (Fin 0)) : ℝ) ≤ 1 := by
  obtain ⟨C, h⟩ := ramseyNumberSqrtEdgeBound_holds
  simpa using h (Fin 0) ⊥ (fun v => Fin.elim0 v)

-- A single constant works even when the centre has unbounded degree.
example : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    (diagonalGraphRamsey (completeBipartiteGraph Unit (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ (C * Real.sqrt n) := by
  obtain ⟨C, h⟩ := ramseyNumberSqrtEdgeBound_holds
  refine ⟨C, fun n hn => ?_⟩
  let G := completeBipartiteGraph Unit (Fin n)
  have edges : G.edgeSet.ncard = n := by
    simp [G, Set.ncard, encard_edgeSet_completeBipartiteGraph]
  have good : ∀ v, ∃ w, G.Adj v w := by
    rintro (u | v)
    · exact ⟨.inr ⟨0, hn⟩, by simp [G]⟩
    · exact ⟨.inl (), by simp [G]⟩
  simpa only [edges] using h _ G good
