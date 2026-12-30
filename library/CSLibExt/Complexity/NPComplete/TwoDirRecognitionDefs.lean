/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
public import CSLibExt.Complexity.NPComplete.PlanarInterconnectionGridDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Recognition of 2-DIR graphs

The input is a binary vertex count and an edge list. A drawing assigns a nondegenerate
closed horizontal or vertical segment to each vertex. Parallel segments are allowed to
intersect, including by coinciding. An undecodable or malformed input is rejected.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

open PlanarInterconnectionGrid (EncodedPoint)

-- These abbreviations compose the proved libraries' grid-point and segment operations.
-- They agree definitionally with the encoding used by SegmentIntersectionCliqueWanted.

/-- A segment code consists of two encoded grid points, without a distinctness requirement. -/
abbrev Seg := EncodedPoint × EncodedPoint

/-- Decode both integer coordinates of a grid point and cast them to the real plane. -/
abbrev toPoint : EncodedPoint → ℝ × ℝ :=
  Prod.map Int.cast Int.cast ∘ GeometricTravelingSalesman.point

/-- The closed segment joining the two decoded endpoints, a singleton if they coincide. -/
abbrev segPoints : Seg → Set (ℝ × ℝ) :=
  Function.uncurry SimpleGraph.Segment ∘ Prod.map toPoint toPoint

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev TwoDirRecognitionInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : TwoDirRecognitionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- A segment whose two endpoints, points with integer coordinates (each integer `p - q` encoded
by a pair `(p, q)` of naturals), are distinct points, and that is horizontal (equal
y-coordinates) or vertical (equal x-coordinates). -/
def IsAxisSegment (σ : Seg) : Prop :=
  toPoint σ.1 ≠ toPoint σ.2 ∧ ((toPoint σ.1).2 = (toPoint σ.2).2 ∨ (toPoint σ.1).1 = (toPoint σ.2).1)

/-- `G` is a 2-DIR graph: some assignment of horizontal or vertical segments to the vertices makes
two distinct vertices adjacent exactly when their segments intersect. -/
def IsTwoDir {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ rep : Fin n → Seg, (∀ v, IsAxisSegment (rep v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (segPoints (rep u) ∩ segPoints (rep v)).Nonempty)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : TwoDirRecognitionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- The graph is a 2-DIR graph. -/
def TwoDirRecognitionFeasible (i : TwoDirRecognitionInstance) : Prop :=
  IsTwoDir (Graph i)

open Classical in
/-- RECOGNITION OF 2-DIR GRAPHS as a decision problem over bitstrings. -/
noncomputable def twoDirRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TwoDirRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ TwoDirRecognitionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
