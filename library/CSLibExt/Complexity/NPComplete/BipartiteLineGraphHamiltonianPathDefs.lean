/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# HAMILTONIAN PATH on line graphs of bipartite graphs: definitions

INSTANCE: a graph `G = (V, E)` isomorphic to the line graph `L(H)` of some finite bipartite
graph `H` (the vertices of `L(H)` are the edges of `H`, two being adjacent when they share an
endpoint).
QUESTION: does `G` contain a Hamiltonian path, that is, a simple path through every vertex
(endpoints not specified)?

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs`; here the graph must also be
isomorphic to Mathlib's `SimpleGraph.lineGraph` of a graph `H` on some `Fin k` with `H.IsBipartite`.
Isolated vertices of `H` do not change `L(H)`, so a finite vertex type `Fin k` loses nothing.

Undecodable bitstrings, and bitstrings decoding to malformed instances, are no-instances.

Source:
T.-H. Lai and S.-S. Wei, "The edge Hamiltonian path problem is NP-complete for bipartite
graphs", Information Processing Letters 46 (1993), 21-26, doi:10.1016/0020-0190(93)90191-B;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

/-- `G` is the line graph of a bipartite graph: isomorphic to `L(H)` for a bipartite graph `H`
on some `Fin k`. -/
def IsBipartiteLineGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (H : SimpleGraph (Fin k)), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph)

/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance whose graph is the
line graph of a bipartite graph. -/
def WellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ IsBipartiteLineGraph (Graph i)

open Classical in
/-- HAMILTONIAN PATH on line graphs of bipartite graphs as a decision problem over bitstrings. -/
noncomputable def bipartiteLineGraphHamiltonianPathDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
