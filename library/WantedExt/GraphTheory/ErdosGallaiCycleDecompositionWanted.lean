/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/CycleDecomposition.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Neither the source file nor its accompanying license names a copyright holder.
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Linear Erdős–Gallai cycle and single-edge decomposition

The parts partition the **edges**, not the vertices. A cycle is a closed simple walk in the
sense of `SimpleGraph.Walk.IsCycle`; it need not be induced.
-/

namespace MetaMathlibExt

/-- **Linear Erdős–Gallai cycle and single-edge decomposition.** There is an absolute real
constant $C > 0$ such that every simple graph on $n$ labelled vertices has a partition of its
edge set into at most $Cn$ parts, each the edge set of a simple cycle or a singleton containing
an edge of the graph. Parts may share vertices but not edges, and an edgeless graph admits the
empty partition.

Source: OpenAI, *A linear cycle-and-edge decomposition of every graph*, September 24, 2026,
Theorem 1.1, p. 1, and the pinned
[comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CycleDecomposition.lean#L15-L33). -/
public theorem_wanted exists_linear_cycle_edge_decomposition :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ (k : ℕ) (parts : Fin k → Set (Sym2 (Fin n))),
        (∀ i, (∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ parts i = p.edgeSet) ∨
          ∃ e ∈ G.edgeSet, parts i = {e}) ∧
        Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
        (⋃ i, parts i) = G.edgeSet ∧ (k : ℝ) ≤ C * (n : ℝ)

end MetaMathlibExt
