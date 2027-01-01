/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularDefs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# CHROMATIC INDEX of k-regular comparability graphs: definitions

The well-formedness condition and the decision problem of CHROMATIC INDEX of `k`-regular
comparability graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

open MetaMathlibExt.Complexity.NPComplete

/-- Well-formedness of an instance for the fixed degree `k`: the instance is a well-formed
instance of CHROMATIC INDEX of `k`-regular graphs (a simple edge list whose graph is
`k`-regular), and its graph is a comparability graph. -/
def WellFormed (k : ℕ) (i : ChromaticIndexRegular.ChromaticIndexRegularInstance) : Prop :=
  ChromaticIndexRegular.WellFormed k i ∧
    ComparabilityGraphSandwich.IsComparabilityGraph (ChromaticIndexRegular.Graph i)

open Classical in
/-- CHROMATIC INDEX of `k`-regular comparability graphs, for the fixed `k`, as a decision
problem over bitstrings. -/
noncomputable def chromaticIndexRegularComparabilityDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ChromaticIndexRegular.ChromaticIndexRegularInstance) x with
  | some i => decide (WellFormed k i ∧ ChromaticIndexRegular.ChromaticIndexRegularFeasible k i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
