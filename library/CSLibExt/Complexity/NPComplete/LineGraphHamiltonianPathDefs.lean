/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs

/-!
# Hamiltonian paths in line graphs

The input specifies the root graph, not its line graph. The vertices of the line graph are
positions in the input edge list. Well-formedness is required of the root graph only: if it
has a positive vertex count and no edges, the empty path visits all line-graph vertices.
Undecodable strings and malformed root graphs are rejected.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance WellFormed HamiltonianPathUndirectedFeasible)

/-- Two edges, given as vertex pairs, share an endpoint. -/
abbrev ShareEndpoint (e f : ℕ × ℕ) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

/-- The edges of the line graph: the pairs `(a, b)` of edge positions with `a < b < |E|` whose
edges share an endpoint. -/
def lineEdges (i : HamiltonianPathUndirectedInstance) : List (ℕ × ℕ) :=
  (List.range i.2.length).flatMap fun a =>
    ((List.range i.2.length).filter fun b =>
      decide (a < b ∧ ShareEndpoint (i.2.getD a (0, 0)) (i.2.getD b (0, 0)))).map fun b => (a, b)

/-- The line graph of `G` as a HAMILTONIAN PATH (UNDIRECTED) instance: `|E|` vertices and the
line-graph edges. -/
def toLineGraphInstance (i : HamiltonianPathUndirectedInstance) :
    HamiltonianPathUndirectedInstance :=
  (i.2.length, lineEdges i)

open Classical in
/-- HAMILTONIAN PATH IN LINE GRAPHS as a decision problem over bitstrings. -/
noncomputable def lineGraphHamiltonianPathDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathUndirectedFeasible (toLineGraphInstance i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
