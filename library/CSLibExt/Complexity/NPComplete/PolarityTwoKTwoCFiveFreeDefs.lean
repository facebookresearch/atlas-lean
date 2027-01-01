/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PolarityDefs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# POLARITY OF (2K₂, C₅)-FREE GRAPHS: definitions

`WellFormed` tests the edge list and excludes two induced subgraphs: a pair of disjoint edges
(`SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2`) and a 5-cycle (`SimpleGraph.cycleGraph 5`).
The instance, its graph and the feasibility predicate, which asks for a partition as in
`PolarityTriangleFree.IsPolar`, are in `PolarityDefs`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range) with no induced `2K₂`
and no induced `C₅`. -/
def WellFormed (i : PolarityTwoKTwoCFiveFreeInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    ¬ (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2).IsIndContained (Graph i) ∧
    ¬ (SimpleGraph.cycleGraph 5).IsIndContained (Graph i)

open Classical in
/-- POLARITY OF (2K₂, C₅)-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def polarityTwoKTwoCFiveFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PolarityTwoKTwoCFiveFreeInstance) x with
  | some i => decide (WellFormed i ∧ PolarityTwoKTwoCFiveFreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFree
