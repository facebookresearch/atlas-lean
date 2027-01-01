/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Complexity.NPComplete.PolarityDefs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# POLARITY ON TRIANGLE-FREE GRAPHS: definitions

The graph has a binary vertex count and an edge list. A polar partition puts a complete
multipartite graph on one side and a cluster graph on the other. Triangle-freeness is a
condition on the whole graph, including edges between the two sides.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev PolarityTriangleFreeInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : PolarityTriangleFreeInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and the graph is
triangle-free. -/
def WellFormed (i : PolarityTriangleFreeInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).CliqueFree 3

/-- The graph is polar. -/
def PolarityTriangleFreeFeasible (i : PolarityTriangleFreeInstance) : Prop :=
  IsPolar (Graph i)

open Classical in
/-- POLARITY ON TRIANGLE-FREE GRAPHS as a decision problem over bitstrings. -/
noncomputable def polarityTriangleFreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PolarityTriangleFreeInstance) x with
  | some i => decide (WellFormed i ∧ PolarityTriangleFreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree
