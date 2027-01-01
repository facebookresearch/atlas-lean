/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.DegenerateGraphRamsey

open MathlibExt.GraphTheory.DegenerateGraphRamseyErdosProblem163Wanted

/- The same constant works for all vertex counts and the literal induced-subset
degree condition. -/
example (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ W : Set (Fin n), W.Nonempty → ∃ v ∈ W, (G.neighborSet v ∩ W).ncard ≤ d) →
    (SimpleGraph.graphPairRamsey G G : ℝ) ≤ C * n := by
  obtain ⟨C, hC⟩ := degenerateGraphsLinearRamsey_holds d hd
  exact ⟨C, fun n G h => hC n G fun W hW _ => h W hW⟩

example (G : SimpleGraph (Fin 0)) : G.diagonalGraphRamsey = 0 := by
  obtain ⟨C, hC⟩ := degenerateGraphsLinearRamsey_holds 1 le_rfl
  have h := hC 0 G (fun _ h _ => by obtain ⟨v, _⟩ := h; exact Fin.elim0 v)
  simpa using h
