/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SegmentIntersectionCliqueDefs

/-!
# GRAPH 3-COLORABILITY of segment intersection graphs: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionWanted` use, moved here from
that module so that their proofs can import them from `CSLibExt`.

INSTANCE: a finite set of straight line segments in the plane, each given by the integer
coordinates of its two (distinct) endpoints. QUESTION: is the intersection graph of the segments
`3`-colorable?
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection

open SegmentIntersectionClique (Seg toPoint segPoints)

/-- An instance: the list of segments. -/
abbrev ThreeColorabilitySegmentIntersectionInstance := List Seg

/-- The intersection graph of the segments: `SegmentIntersectionClique.Graph`, whose bound
component (here `0`) does not affect the graph. -/
def Graph (i : ThreeColorabilitySegmentIntersectionInstance) : SimpleGraph (Fin i.length) :=
  SegmentIntersectionClique.Graph (i, 0)

/-- Well-formedness of an instance: every segment has distinct endpoints, and the segments are
pairwise distinct as point sets. -/
def WellFormed (i : ThreeColorabilitySegmentIntersectionInstance) : Prop :=
  (∀ σ ∈ i, toPoint σ.1 ≠ toPoint σ.2) ∧ (i.map segPoints).Nodup

/-- The intersection graph of the segments is `3`-colorable. -/
def ThreeColorabilitySegmentIntersectionFeasible
    (i : ThreeColorabilitySegmentIntersectionInstance) : Prop :=
  (Graph i).Colorable 3

open Classical in
/-- GRAPH 3-COLORABILITY of segment intersection graphs as a decision problem over bitstrings. -/
noncomputable def threeColorabilitySegmentIntersectionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ThreeColorabilitySegmentIntersectionInstance) x with
  | some i => decide (WellFormed i ∧ ThreeColorabilitySegmentIntersectionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
