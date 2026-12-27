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
# TREEWIDTH on co-bipartite graphs

The language requires a simple edge list whose graph has a bipartite complement, and rejects a
malformed encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is co-bipartite: its complement is bipartite, so its vertices split into two cliques. -/
def CoBipartiteWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ (Graph i)ᶜ.IsBipartite

open Classical in
/-- TREEWIDTH OF CO-BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthCoBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (CoBipartiteWellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
