/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-!
# GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs: definitions

The diamond (`K_4` on `Fin 4` minus the edge `{0, 1}`), well-formedness of a GRAPH
K-COLORABILITY instance on `(K_4, claw, diamond)`-free graphs (a well-formed edge-list instance
with `0 < K`, no `K_4`, and no induced claw or diamond), and the decision problem
`coloringK4ClawDiamondFreeDec` over bitstrings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

/-- The diamond: `K_4` on `Fin 4` minus the edge `{0, 1}`. -/
abbrev diamond : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- Well-formedness of an instance: a well-formed GRAPH K-COLORABILITY instance (a simple graph
given by an edge list), `K` is positive, the graph has no `K_4`, and neither the claw
`K_{1,3}` nor the diamond is an induced subgraph of it. -/
def WellFormed (i : GraphColoring.GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ (GraphColoring.Graph i).CliqueFree 4 ∧
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained (GraphColoring.Graph i) ∧
    ¬ diamond.IsIndContained (GraphColoring.Graph i)

open Classical in
/-- GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs as a decision problem over
bitstrings. -/
noncomputable def coloringK4ClawDiamondFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoring.GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
