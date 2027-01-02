/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityMonopolarSat3DecPolyManyOneRedThreeColorabilityMonopolar
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# MONOPOLARITY OF TRIANGLE-FREE GRAPHS

INSTANCE: a finite simple undirected graph `G = (V, E)` with no triangle.
QUESTION: is `G` monopolar, that is, can `V` be partitioned into a stable set and a set inducing a
disjoint union of cliques?

Monopolarity is `ThreeColorabilityMonopolar.IsMonopolar`, defined next to the reduction from
3SAT to 3-COLORABILITY OF MONOPOLAR GRAPHS, and triangle-freeness is Mathlib's
`SimpleGraph.CliqueFree 3`. The instance is a vertex count and an edge list on `Fin n`,
with the usual simple-edge-list well-formedness, and the graph is
`Cslib.Complexity.Karp.edgeGraph`.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree

/-- An instance: vertex count and edge list. -/
abbrev MonopolarityTriangleFreeInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : MonopolarityTriangleFreeInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`, and the
graph has no triangle. -/
def WellFormed (i : MonopolarityTriangleFreeInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).CliqueFree 3

/-- The graph is monopolar. -/
def MonopolarityTriangleFreeFeasible (i : MonopolarityTriangleFreeInstance) : Prop :=
  ThreeColorabilityMonopolar.IsMonopolar (Graph i)

open Classical in
/-- MONOPOLARITY OF TRIANGLE-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def monopolarityTriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MonopolarityTriangleFreeInstance) x with
  | some i => decide (WellFormed i ∧ MonopolarityTriangleFreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree
