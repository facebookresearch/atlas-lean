/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchingComponentFace

namespace MatchingComponentFaceTest
open SimpleGraph SimpleGraph.MatchingFace
open MathlibExt.Combinatorics.MatchingPolytopeWanted

private abbrev G := (⊤ : SimpleGraph (Fin 4))
private def edge (a b : Fin 4) (ne : a ≠ b) : G.edgeSet := ⟨s(a, b), ne⟩
private abbrev e01 := edge 0 1 (by decide)
private abbrev e23 := edge 2 3 (by decide)
private abbrev e12 := edge 1 2 (by decide)
private abbrev e30 := edge 3 0 (by decide)
private def single (a b : Fin 4) (ne : a ≠ b) : G.Subgraph := G.subgraphOfAdj ne
private lemma single_ok (a b : Fin 4) (h : a ≠ b) : (single a b h).IsMatching :=
  Subgraph.IsMatching.subgraphOfAdj h
private lemma single_labels (a b : Fin 4) (h : a ≠ b) :
    labels (single a b h) = ({edge a b h} : Set G.edgeSet) := by
  ext e; change e.val ∈ (G.subgraphOfAdj h).edgeSet ↔ _
  rw [edgeSet_subgraphOfAdj]
  change e.val = (edge a b h).val ↔ e = edge a b h
  exact Subtype.ext_iff.symm

-- One alternating path of length two, versus two disjoint single-edge components.
example : componentCount G {e01} {e12} = 1 := by decide +kernel
example : componentCount G {e01} {e23} = 2 := by decide +kernel
-- An alternating four-cycle gives a segment, not a square.
example : componentCount G {e01, e23} {e12, e30} = 1 := by decide +kernel
-- Common edges are not components; identical endpoint vectors span a point.
example : componentCount G {e01, e23} {e01} = 1 ∧ componentCount G {e01} {e01} = 0 := by
  decide +kernel

-- These assertions concern the actual face of the convex hull in the six edge coordinates
-- of K₄. Unused ambient edges must not connect the two disjoint differences.
private abbrev M := single 0 1 (by decide)
private abbrev N := single 2 3 (by decide)
private lemma count_two : Nat.card (difference G.lineGraph (labels M) (labels N)).ConnectedComponent
    = 2 := by
  rw [← face_dimension (single_ok ..) (single_ok ..)]
  rw [← componentCount_eq ({e01} : Finset G.edgeSet) {e23} (single_ok ..) (single_ok ..)
    (by simp [single_labels]) (by simp [single_labels])]
  decide +kernel
example : Module.finrank ℝ (affineSpan ℝ (face M N)).direction = 2 :=
  (face_dimension (single_ok ..) (single_ok ..)).trans count_two
example : Nat.card ((face M N).extremePoints ℝ) = 4 := by
  rw [vertex_count (single_ok ..) (single_ok ..), count_two]; norm_num

-- Incident singleton matchings really span a segment that is extreme in the ambient polytope.
private abbrev P := single 1 2 (by decide)
example : IsExtreme ℝ (matchingPolytope G) (segment ℝ (edgeIncidence G M) (edgeIncidence G P)) := by
  apply (segment_extreme_iff (single_ok ..) (single_ok ..) ?_).mpr
  · apply (adjacent_iff (single_ok ..) (single_ok ..)).mp
    rw [← componentCount_eq ({e01} : Finset G.edgeSet) {e12} (single_ok ..) (single_ok ..)
      (by simp [single_labels]) (by simp [single_labels])]
    decide +kernel
  · intro eq
    have h := congrFun eq e01
    have good : e01 ∈ labels M := by simp [M, single_labels]
    have bad : e01 ∉ labels P := by rw [single_labels]; decide
    change e01.val ∈ M.edgeSet at good
    change e01.val ∉ P.edgeSet at bad
    simp [edgeIncidence, good, bad] at h

end MatchingComponentFaceTest
