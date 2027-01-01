/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# TREEWIDTH on bipartite graphs

The instance type, graph, well-formedness and question are those of TREEWIDTH
(`CSLibExt.Complexity.NPComplete.TreewidthDefs`), with bipartiteness added to well-formedness.
The definitions are used by `CSLibExt.Complexity.NPComplete.TreewidthBipartiteHardness` and
`CSLibExt.Complexity.NPComplete.TreewidthBipartiteMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is bipartite: its vertices split into two independent sets. -/
def BipartiteWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ (Graph i).IsBipartite

open Classical in
/-- TREEWIDTH OF BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (BipartiteWellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
