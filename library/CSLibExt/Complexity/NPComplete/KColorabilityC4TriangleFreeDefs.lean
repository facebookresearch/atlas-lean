/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-!
# GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS: definitions

Instance well-formedness and the bitstring decision problem for GRAPH K-COLORABILITY OF
`(C_4, triangle)`-FREE GRAPHS, restricting CHROMATIC NUMBER OF `H`-FREE GRAPHS
(`CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs`) for `H = C_4` to graphs that
also have no triangle (`SimpleGraph.CliqueFree 3`).

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

/-- Well-formedness of an instance: a well-formed CHROMATIC NUMBER OF H-FREE GRAPHS instance for
`H = C_4` (a simple edge list, a positive bound `K`, and no induced `C_4` in the graph) whose graph
also has no triangle (no 3-clique). -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  ChromaticNumberHFreeGraphs.WellFormed (SimpleGraph.cycleGraph 4) i ∧
    (GraphColoring.Graph i).CliqueFree 3

open Classical in
/-- GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def kColorabilityC4TriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree
