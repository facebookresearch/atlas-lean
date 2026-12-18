/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ChromaticDirectedPath
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open SimpleGraph

-- Every orientation of a complete graph has a directed path containing every vertex,
-- even if the orientation has cycles. In fact allowing both directions does not hurt.
example {V : Type*} [Fintype V] (D : Digraph V) (h : D.toSimpleGraphInclusive = ⊤) :
    ∃ p ∈ D.paths, ∀ v, v ∈ p := by
  classical
  obtain ⟨p, hp, hlen⟩ := D.exists_path_ge_chromaticNumber
  rw [h, chromaticNumber_top] at hlen
  have hn : Fintype.card V ≤ p.length := by exact_mod_cast hlen
  have he := p.toFinset.eq_univ_of_card (by
    rw [List.toFinset_card_of_nodup hp.2]; exact le_antisymm hp.2.length_le_card hn)
  exact ⟨p, hp, fun v => List.mem_toFinset.mp (he ▸ Finset.mem_univ v)⟩

private def forwardPath : Digraph (Fin 3) := ⟨fun u v => u.val + 1 = v.val⟩

private lemma forward_orientation : (pathGraph 3).IsOrientation forwardPath.Adj := by
  refine ⟨fun u v h => (pathGraph_adj ..).2 (Or.inl h), fun u v h => ?_⟩
  change (_ ∧ ¬(_ + 1 = _)) ∨ ((_ + 1 = _) ∧ ¬(_ + 1 = _))
  rcases (pathGraph_adj ..).1 h with huv | hvu
  · exact Or.inl ⟨huv, by omega⟩
  · exact Or.inr ⟨hvu, by omega⟩

-- Orienting P₃ straight through gives order three, whereas the minimum over its
-- orientations is two. Thus the min–max statement does not mean equality for every orientation.
example : (pathGraph 3).IsOrientation forwardPath.Adj ∧ forwardPath.longestPathOrder = 3 ∧
    ∃ D : Digraph (Fin 3), (pathGraph 3).IsOrientation D.Adj ∧ D.longestPathOrder = 2 := by
  have path : [0, 1, 2] ∈ forwardPath.paths := by
    refine ⟨?_, by decide⟩
    simp [List.isChain_cons_cons, forwardPath]
  have hlow := forwardPath.longestPathOrder_isGreatest.2 (Set.mem_image_of_mem List.length path)
  obtain ⟨p, hp, len⟩ := forwardPath.longestPathOrder_isGreatest.1
  have hu : p.length ≤ 3 := by simpa using hp.2.length_le_card
  have opt := ((pathGraph 3).isLeast_longestPathOrder_orientations).1
  rw [chromaticNumber_pathGraph 3 (by decide)] at opt
  exact ⟨forward_orientation, le_antisymm (len ▸ hu) hlow, opt⟩

-- On no vertices the sole directed path is the empty list; in particular the minimum
-- does not require an exception for the absence of a nonempty path.
example (D : Digraph (Fin 0)) : D.longestPathOrder = 0 := by
  obtain ⟨p, hp, len⟩ := D.longestPathOrder_isGreatest.1
  have hu := hp.2.length_le_card
  simpa [len] using hu
