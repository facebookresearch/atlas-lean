/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# FEEDBACK VERTEX SET on comparability graphs: definitions

These definitions are used by `CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP`
and `WantedExt.Complexity.NPComplete.FeedbackVertexSetComparabilityWanted`.

## References

- [Garey and Johnson, *Computers and Intractability* (problem GT7)][garey1979computers]
  (not read; unverified): cited for problem `[GT7]` FEEDBACK VERTEX SET.
- [A. Brandstädt, S. Brito, S. Klein, L. T. Nogueira and F. Protti, *Cycle transversals in perfect
  graphs and cographs*][brandstadt2013cycle] (not read; unverified): cited for NP-hardness of
  cycle transversals on bipartite graphs of maximum degree four, which are comparability graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is a
comparability graph. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ ComparabilityGraphSandwich.IsComparabilityGraph (Graph i)

open Classical in
/-- FEEDBACK VERTEX SET on comparability graphs as a decision problem over bitstrings. -/
noncomputable def feedbackVertexSetComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability
