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

Instance well-formedness and the bitstring decision problem for CHROMATIC NUMBER OF `H`-FREE
GRAPHS, restricting GRAPH COLORING (`CSLibExt.Complexity.NPComplete.GraphColoringDefs`) to graphs
with no induced subgraph isomorphic to a fixed simple graph `H` on `Fin h` and a positive bound
`K` on the number of colors.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.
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
