/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-!
# CHROMATIC NUMBER OF H-FREE GRAPHS: definitions

Fix a finite simple graph `H` on `Fin h`.
INSTANCE: a finite simple undirected graph `G = (V, E)` with no induced subgraph isomorphic to `H`,
and a positive integer `K`.
QUESTION: is `G` properly `K`-colorable?

This restricts GRAPH COLORING (`GraphColoringDefs`) to `H`-free graphs, reusing its instance type
`GraphColoring.GraphColoringInstance`, graph `GraphColoring.Graph`, well-formedness
`GraphColoring.WellFormed`, and question `GraphColoring.GraphColoringFeasible`. `WellFormed` adds
`0 < K` and `¬ H.IsIndContained (GraphColoring.Graph i)`.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
  Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC
  NUMBER) (not read; unverified).
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without
  forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture
  Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23
  (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

/-- Well-formedness of an instance for the forbidden graph `H`: it is a well-formed GRAPH
COLORING instance (a simple graph given by an edge list), `K` is positive, and `H` is not an
induced subgraph of its graph. -/
def WellFormed {h : ℕ} (H : SimpleGraph (Fin h)) (i : GraphColoring.GraphColoringInstance) :
    Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ ¬ H.IsIndContained (GraphColoring.Graph i)

open Classical in
/-- CHROMATIC NUMBER OF `H`-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def chromaticNumberHFreeGraphsDec {h : ℕ} (H : SimpleGraph (Fin h)) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed H i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
