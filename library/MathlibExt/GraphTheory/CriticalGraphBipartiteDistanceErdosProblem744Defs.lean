/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.CriticalGraphBipartiteDistanceErdosProblem744

@[expose] public section

namespace MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

/-- Erdős Problem 744, main question: for every large fixed `k`, `f_k(n) → ∞`, where `f_k(n)` is
the least number of edges whose deletion makes some `k`-critical graph on `n` vertices bipartite;
i.e. for every `M`, for all large `n`, every `k`-critical graph on `n` vertices needs at least `M`
deletions. -/
def criticalBipartiteDistanceTendsToInfinity : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    IsCritical G k → ∀ c : Fin n → Bool, 2 * M ≤ monochromaticPairs G c

end MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted
