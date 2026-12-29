/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import CSLibExt.Complexity.NPComplete.RayIntersectionCliqueDefs

/-!
# CLIQUE in segment intersection graphs: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.SegmentIntersectionCliqueWanted` and the modules importing it
use, moved here from that module so that their proofs can import them from `CSLibExt`: integer
points and segments, their points in `ℝ × ℝ`, and the intersection graph of a list of segments.
Integers are encoded as pairs `(p, q)` of naturals standing for `p - q` (`toInt`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique

open RayIntersectionClique (toInt)

/-- A point with integer coordinates `(x, y)`, each encoded as a pair of naturals. -/
abbrev IntPoint := (ℕ × ℕ) × (ℕ × ℕ)

/-- A segment, given by its two endpoints. -/
abbrev Seg := IntPoint × IntPoint

/-- An instance: the segments and the bound `K`. -/
abbrev SegmentIntersectionCliqueInstance := List Seg × ℕ

/-- The point of the real plane with the encoded integer coordinates. -/
def toPoint (p : IntPoint) : ℝ × ℝ := ((toInt p.1 : ℝ), (toInt p.2 : ℝ))

/-- The point set of a segment: the closed segment between its endpoints. -/
def segPoints (σ : Seg) : Set (ℝ × ℝ) :=
  SimpleGraph.Segment (toPoint σ.1) (toPoint σ.2)

/-- The intersection graph of the segments: one vertex per list entry, two distinct entries
adjacent when their segments share a point. -/
def Graph (i : SegmentIntersectionCliqueInstance) : SimpleGraph (Fin i.1.length) :=
  SimpleGraph.fromRel fun a b => (segPoints (i.1.get a) ∩ segPoints (i.1.get b)).Nonempty

end MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique
