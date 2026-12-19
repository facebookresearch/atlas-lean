/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MinimumAreaPolygonalizationDefs

/-!
# MAXIMUM AREA POLYGONALIZATION: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MaximumAreaPolygonalizationWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`.

INSTANCE: a finite set `S` of points in the plane with integer coordinates, and a rational `A`.
QUESTION: is there a simple polygon with vertex set exactly `S` and area at least `A`?

The instance, its well-formedness, the polygon and its area are those of
`MinimumAreaPolygonalizationDefs`, reused unchanged: `MinimumAreaPolygonalizationInstance` (the
listed points with integer coordinates and `A` as a `QuadraticProgramming.RatCode`),
`MinimumAreaPolygonalization.WellFormed` (distinct points, positive denominator), a polygon with
vertex set exactly `S` as a permutation `σ` of the listed points, simple in the sense of the
shared `MathlibExt.Geometry.SegmentVisibilityShared.IsSimplePolygon`, and its enclosed area given
by the shoelace formula `|twiceSignedArea i σ| / 2`. Only the direction of the area bound
changes: at least `A` instead of at most `A`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
S. P. Fekete, "On simple polygonalizations with optimal area", Discrete & Computational
Geometry 23 (2000), 73-110, doi:10.1007/PL00009492, Theorem 4.1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (ratVal)
open MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
  (MinimumAreaPolygonalizationInstance WellFormed point twiceSignedArea)

/-- Some simple polygon with vertex set exactly `S` has area at least `A`: some cyclic order `σ`
of the points gives a simple polygon `p_{σ 0}, …, p_{σ (n-1)}` whose shoelace area is at least
`A`. -/
def MaximumAreaPolygonalizationFeasible (i : MinimumAreaPolygonalizationInstance) : Prop :=
  ∃ σ : Equiv.Perm (Fin i.1.length),
    MathlibExt.Geometry.SegmentVisibilityShared.IsSimplePolygon (point i ∘ σ) ∧
      ratVal i.2 ≤ (|twiceSignedArea i σ| : ℚ) / 2

open Classical in
/-- MAXIMUM AREA POLYGONALIZATION as a decision problem over bitstrings. -/
noncomputable def maximumAreaPolygonalizationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumAreaPolygonalizationInstance) x with
  | some i => decide (WellFormed i ∧ MaximumAreaPolygonalizationFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
