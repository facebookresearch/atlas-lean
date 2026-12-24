/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# (2,1)-DEFECTIVE COLORING of planar graphs

An instance describes a simple graph by its vertex count and edge list. A valid coloring
assigns each vertex one of two colors and allows at most one neighbor of its own color.
The decision problem rejects malformed encodings and nonplanar graphs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanar

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev DefectiveColoringTwoOnePlanarInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : DefectiveColoringTwoOnePlanarInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`, and the
graph is planar. -/
def WellFormed (i : DefectiveColoringTwoOnePlanarInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsPlanar

open Classical in
/-- The graph is `(2, 1)`-colorable: some coloring `c` with `2` colors gives every vertex at
most `1` neighbor of its own color. -/
def DefectiveColoringTwoOnePlanarFeasible (i : DefectiveColoringTwoOnePlanarInstance) : Prop :=
  ∃ c : Fin i.1 → Fin 2, ∀ v : Fin i.1,
    (((Graph i).neighborFinset v).filter fun u => c u = c v).card ≤ 1

open Classical in
/-- (2,1)-DEFECTIVE COLORING of planar graphs as a decision problem over bitstrings. -/
noncomputable def defectiveColoringTwoOnePlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DefectiveColoringTwoOnePlanarInstance) x with
  | some i => decide (WellFormed i ∧ DefectiveColoringTwoOnePlanarFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanar
