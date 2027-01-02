/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.IndependentSetDefs

/-!
# INDEPENDENT SET on locally connected graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.IndependentSetLocallyConnectedWanted` use, moved here unchanged
so that their proofs can import them. The instance, the graph and the question are those of
`CSLibExt.Complexity.NPComplete.IndependentSetDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), `0 < K ≤ n`, and the
graph is locally connected (every open neighbourhood induces a connected graph). -/
def WellFormed (i : TriangleFreeIndependentSetInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ ∀ v, ((Graph i).induce ((Graph i).neighborSet v)).Connected

open Classical in
/-- INDEPENDENT SET on locally connected graphs as a decision problem over bitstrings. -/
noncomputable def independentSetLocallyConnectedDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (WellFormed i ∧ TriangleFreeIndependentSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
