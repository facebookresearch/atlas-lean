/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# CHROMATIC INDEX of k-regular graphs: definitions

The instance, graph, well-formedness and feasibility of CHROMATIC INDEX of `k`-regular graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev ChromaticIndexRegularInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : ChromaticIndexRegularInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

open Classical in
/-- Well-formedness of an instance for the fixed degree `k`: the edge list describes a simple
graph (no duplicate edges in either orientation, no self-loops, endpoints in range), and the
graph is `k`-regular: every vertex has degree exactly `k`. -/
def WellFormed (k : ℕ) (i : ChromaticIndexRegularInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsRegularOfDegree k

/-- The edges can be colored with `k` colors, edges sharing an endpoint getting different
colors: the line graph is `k`-colorable (chromatic index at most `k`). -/
def ChromaticIndexRegularFeasible (k : ℕ) (i : ChromaticIndexRegularInstance) : Prop :=
  (Graph i).lineGraph.Colorable k

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
