/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.BipartiteMinDegreeTuranErdosProblem147

/-! # Reading the answer to Erdős Problem 147 -/

open Filter Asymptotics
open MathlibExt.GraphTheory.BipartiteMinDegreeTuranErdosProblem147Wanted

-- The refutation gives one bipartite graph that fails for every `ε > 0`.
example : ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V)
    (_ : DecidableRel H.Adj), H.IsBipartite ∧ 2 ≤ H.minDegree ∧ ∀ ε : ℝ, 0 < ε →
      ¬ (fun n : ℕ => (n : ℝ) ^ (2 - 1 / ((H.minDegree : ℝ) - 1) + ε)) =O[atTop]
        fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ) := by
  have h := bipartiteMinDegreeTuranExponent_refuted
  unfold bipartiteMinDegreeTuranExponent at h
  push Not at h
  obtain ⟨V, _, hV, H, _, h⟩ := h
  exact ⟨V, _, hV, H, _, h⟩

-- A single edge is bipartite, but its minimum degree is one, where the exponent is undefined.
example : (⊤ : SimpleGraph Bool).IsBipartite ∧ (⊤ : SimpleGraph Bool).minDegree = 1 :=
  ⟨(SimpleGraph.Coloring.mk (G := ⊤) id fun h => h).colorable, by decide⟩
