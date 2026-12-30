/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-!
# Independent set on planar regular Hamiltonian graphs

The language requires a binary vertex count, an edge list, and a positive size threshold
at most the vertex count. For each fixed degree the language checks all graph restrictions,
including planarity and Hamiltonicity. Inputs that fail to decode are rejected.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

open Classical in
/-- Well-formedness of an instance for a fixed `k`: the edge list describes a simple graph on
`Fin n` (no duplicate edges in either orientation, no self-loops, endpoints in range),
`0 < K ≤ |V|`, and the graph is planar, `k`-regular and Hamiltonian. -/
def WellFormed (k : ℕ) (i : TriangleFreeIndependentSetInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ (Graph i).IsPlanar ∧ (Graph i).IsRegularOfDegree k ∧
      (Graph i).IsHamiltonian

open Classical in
/-- INDEPENDENT SET on planar `k`-regular Hamiltonian graphs as a decision problem over
bitstrings. -/
noncomputable def independentSetPlanarRegularHamiltonianDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (WellFormed k i ∧ TriangleFreeIndependentSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
