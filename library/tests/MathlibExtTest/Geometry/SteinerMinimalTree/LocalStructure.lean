/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LengthSpace
import MathlibExt.Geometry.SteinerMinimalTree.LocalStructure

/-! # Tests for the local structure of planar Steiner minimal trees -/

namespace MathlibExtTest.Geometry.SteinerMinimalTree.LocalStructure

open MathlibExt.Geometry.SteinerMinimalTree
open MathlibExt.Geometry.SteinerRatio
open WantedExt.Geometry.SteinerMinimalTreeWanted
open scoped EuclideanGeometry Real

variable {M W : Finset Plane} {hM : M.Nonempty} {G : SimpleGraph W} [DecidableRel G.Adj]

-- Every edge can be drawn: the straight path has the length that the first clause asks for.
example (x y : Plane) : eVariationOn (Path.segment x y) Set.univ = edist x y :=
  (Path.eVariationOn_segment_le x y).antisymm <| by
    simpa using eVariationOn.edist_le (Path.segment x y) (Set.mem_univ 0) (Set.mem_univ 1)

-- A curve that leaves the segment is longer than the edge.
example (hG : (isSteinerMinimalTree M hM W G).1) {x y : W} (hxy : G.Adj x y)
    (γ : Path (x : Plane) y) (t : unitInterval) (ht : γ t ∉ segment ℝ (x : Plane) y) :
    edist (x : Plane) y < eVariationOn γ Set.univ := by
  refine lt_of_le_of_ne ?_ fun h => ht ?_
  · simpa using eVariationOn.edist_le γ (Set.mem_univ 0) (Set.mem_univ 1)
  · exact (local_structure hG).1 hxy γ h.symm ▸ Set.mem_range_self t

-- A nonterminal is not a leaf, and with two neighbours it lies strictly between them.
example (hG : (isSteinerMinimalTree M hM W G).1) {v : W} (hv : (v : Plane) ∉ M) :
    G.degree v ≠ 1 ∧ (G.degree v = 2 → ∀ a b : W, G.Adj v a → G.Adj v b → a ≠ b →
      Sbtw ℝ (a : Plane) v b) :=
  ⟨fun h => hv ((local_structure hG).2.1 v h), fun h _ _ ha hb hab =>
    EuclideanGeometry.angle_eq_pi_iff_sbtw.mp ((local_structure hG).2.2.2 v hv h ha hb hab)⟩

-- The angle at a vertex is never a right angle.
example (hG : (isSteinerMinimalTree M hM W G).1) {v a b : W} (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) : ∠ (a : Plane) v b ≠ π / 2 := by
  have := (local_structure hG).2.2.1 ha hb hab
  intro h
  linarith [Real.pi_pos]

/-! The segment between two points is a Steiner minimal tree for them. -/

-- A tree is at least as long as the distance between any two of its vertices: a path joins them.
private theorem dist_le_totalLength {W : Finset Plane} {T : SimpleGraph W} (hT : T.IsTree)
    (x y : W) : dist (x : Plane) y ≤ totalLength T := by
  classical
  let g (e : Sym2 W) : ℝ := edgeLength (e.map Subtype.val)
  have walk {u v : W} (p : T.Walk u v) : dist (u : Plane) v ≤ (p.edges.map g).sum := by
    induction p with
    | nil => simp
    | @cons u v w _ _ ih =>
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
      exact (dist_triangle (u : Plane) v w).trans (add_le_add_right ih _)
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
  refine (walk p).trans ?_
  rw [← List.sum_toFinset g hp.isTrail.edges_nodup]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun e he => SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
    fun _ _ _ => edgeLength_nonneg _

private theorem isSteinerMinimalTree_pair [DecidableEq Plane] {x y : Plane} (hxy : x ≠ y) :
    IsSteinerMinimalTree {x, y} {x, y} ⊤ := by
  have hne : ({x, y} : Finset Plane).Nonempty := ⟨x, by simp⟩
  have := hne.to_subtype
  have hcard : Fintype.card ({x, y} : Finset Plane) = 2 := by simp [Finset.card_pair hxy]
  have hedges : (⊤ : SimpleGraph ({x, y} : Finset Plane)).edgeFinset =
      {s(⟨x, by simp⟩, ⟨y, by simp⟩)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hxy, hxy.symm]
  have htree : (⊤ : SimpleGraph ({x, y} : Finset Plane)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, ← SimpleGraph.edgeFinset_card,
      hedges, Finset.card_singleton]
  have hlen : totalLength (⊤ : SimpleGraph ({x, y} : Finset Plane)) = dist x y := by
    trans ∑ e ∈ (⊤ : SimpleGraph ({x, y} : Finset Plane)).edgeFinset,
      edgeLength (e.map Subtype.val)
    · unfold totalLength
      congr!
    · rw [hedges, Finset.sum_singleton]
      rfl
  have h₁ : totalLength (⊤ : SimpleGraph ({x, y} : Finset Plane)) ≤ steinerLength {x, y} := by
    refine le_csInf (steinerTreeLengths_nonempty hne) ?_
    rintro _ ⟨W, hW, T, hT, rfl⟩
    classical
    exact hlen.trans_le (dist_le_totalLength hT ⟨x, hW (by simp)⟩ ⟨y, hW (by simp)⟩)
  have h₂ : mstLength {x, y} ≤ totalLength (⊤ : SimpleGraph ({x, y} : Finset Plane)) :=
    csInf_le ((steinerTreeLengths_bddBelow _).mono
      (spanningTreeLengths_subset_steinerTreeLengths _)) ⟨_, htree, rfl⟩
  have h₃ := steinerLength_le_mstLength hne
  exact ⟨subset_rfl, htree, by linarith, by linarith⟩

example [DecidableEq Plane] {x y : Plane} (hxy : x ≠ y) (γ : Path x y)
    (h : eVariationOn γ Set.univ = edist x y) : Set.range γ = segment ℝ x y :=
  (local_structure (hM := ⟨x, by simp⟩) ((isSteinerMinimalTree _ _ _ _).2.mpr
    (isSteinerMinimalTree_pair hxy))).1 (x := ⟨x, by simp⟩) (y := ⟨y, by simp⟩)
      (by simpa using hxy) γ h

end MathlibExtTest.Geometry.SteinerMinimalTree.LocalStructure
