/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# ACHROMATIC NUMBER of complements of bipartite graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.AchromaticNumberCoBipartiteWanted` use, moved here so that their
proofs can import them.

INSTANCE: a graph `G = (V, E)` that is the complement of a bipartite graph, and a positive
integer `K ≤ |V|`.
QUESTION: does `G` have achromatic number `K` or greater, i.e., is there a partition of `V` into
disjoint sets `V₁, V₂, ..., V_k`, `k ≥ K`, such that each `Vᵢ` is an independent set for `G` and,
for each pair of distinct sets `Vᵢ, Vⱼ`, `Vᵢ ∪ Vⱼ` is not an independent set for `G`?

The instance and the question are those of ACHROMATIC NUMBER
(`CSLibExt.Complexity.NPComplete.AchromaticNumberDefs`), reused unchanged: vertex count, edge list
on `Fin n` and bound `K`, with `AchromaticNumber.WellFormed` (simple edge list) and
`AchromaticNumber.AchromaticNumberFeasible` (some `q ≥ K` and a proper coloring with colors
`0, …, q - 1`, all used, every two of them adjacent somewhere; its color classes are the sets
`Vᵢ`). The restriction adds to well-formedness that the complement of the graph
`Cslib.Complexity.Karp.edgeGraph n E` is bipartite (Mathlib's `SimpleGraph.IsBipartite`), and the
bound `0 < K ≤ |V|`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberInstance)

/-- Well-formedness of an instance: a well-formed ACHROMATIC NUMBER instance whose graph is the
complement of a bipartite graph, with `0 < K ≤ |V|`. -/
def WellFormed (i : AchromaticNumberInstance) : Prop :=
  AchromaticNumber.WellFormed i ∧ (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1)ᶜ.IsBipartite ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- ACHROMATIC NUMBER of complements of bipartite graphs as a decision problem over
bitstrings. -/
noncomputable def achromaticNumberCoBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := AchromaticNumberInstance) x with
  | some i => decide (WellFormed i ∧ AchromaticNumber.AchromaticNumberFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite
