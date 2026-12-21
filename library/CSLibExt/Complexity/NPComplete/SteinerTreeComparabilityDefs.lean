/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# STEINER TREE IN GRAPHS (unit weights) on comparability graphs: definitions

These definitions are used by `CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityMemNP` and
`WantedExt.Complexity.NPComplete.SteinerTreeComparabilityWanted`.

## References

- [Garey and Johnson, *Computers and Intractability* (problem ND12)][garey1979computers]
  (not read; unverified): cited for problem `[ND12]` STEINER TREE IN GRAPHS and its equal-weight
  bipartite comment.
- [D. S. Johnson, *The NP-completeness column: an ongoing guide*][johnson1985np]
  (not read; unverified): cited for Table 1 listing unweighted STEINER TREE IN GRAPHS as
  NP-complete for comparability graphs.
- [H. Müller and A. Brandstädt, *The NP-completeness of Steiner tree and dominating set for chordal
  bipartite graphs*][muller1987steiner] (not read; unverified): cited for NP-completeness on
  chordal bipartite graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, its graph is a comparability graph, it has at least one vertex, and the
bound `B` is positive. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    ComparabilityGraphSandwich.IsComparabilityGraph (SteinerTree.Graph i i.2.1) ∧ 0 < i.1 ∧
    0 < i.2.2.2

open Classical in
/-- STEINER TREE IN GRAPHS (unit weights) on comparability graphs as a decision problem over
bitstrings. -/
noncomputable def steinerTreeComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability
