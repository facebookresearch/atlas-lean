/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import MathlibExt.Combinatorics.Graph.MengerVertex
public import MathlibExt.Combinatorics.SimpleGraph.MengerEdge
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
import MathlibExt.Combinatorics.Graph.Fans

/-!
# The global forms of Menger's theorem

For vertex connectivity, take a fan to the destination and some of its neighbors. Closing its
other legs with one more edge handles adjacent endpoints as well as nonadjacent ones. For edge
connectivity, the local edge max-min theorem already applies to all distinct pairs.
-/

namespace SimpleGraph

open MathlibExt.Combinatorics.Graph.Fans
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted

variable {V : Type*} {G : SimpleGraph V} {s t : V} {k : ℕ}

-- A fan leg ending at a neighbor can be closed by one edge, keeping track of its support.
private lemma close_leg {x : V} (p : G.Path s x)
    (hx : x = t ∨ G.Adj x t ∧ t ∉ p.val.support) :
    ∃ q : G.Path s t, x ∈ q.val.support ∧ ∀ z ∈ q.val.support, z = t ∨ z ∈ p.val.support := by
  rcases hx with rfl | ⟨hxt, ht⟩
  · exact ⟨p, p.val.end_mem_support, fun _ hz ↦ Or.inr hz⟩
  · refine ⟨⟨_, p.property.concat ht hxt⟩, ?_, ?_⟩
    · exact p.val.support_subset_support_concat hxt p.val.end_mem_support
    · simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
      exact fun _ ↦ Or.symm

private lemma independent_paths_of_connected [Fintype V] (hG : G.IsVertexConnected k)
    (hst : s ≠ t) : ∃ P : Fin k ↪ G.Path s t, IsInternallyVertexDisjointSTPaths P := by
  classical
  cases k with
  | zero => exact ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | succ n =>
    -- The neighbors of t separate it from all other vertices.
    have hd : n + 1 ≤ (G.neighborFinset t).card := by
      apply separator_card_ge_of_isVertexConnected hG t (Finset.univ.erase t) (by simp)
      · have := hG.card_gt
        simp; omega
      · refine ⟨G.notMem_neighborFinset_self t, fun b hb p ↦ ?_⟩
        have hbt : b ≠ t := (Finset.mem_erase.mp hb).1
        exact ⟨p.snd, p.getVert_mem_support 1, (G.mem_neighborFinset _ _).mpr (p.adj_snd
          (Walk.not_nil_of_ne hbt.symm))⟩
    have hn : n ≤ ((G.neighborFinset t).erase s).card := by
      by_cases hs : s ∈ G.neighborFinset t
      · have := Finset.card_erase_add_one hs; omega
      · rw [Finset.erase_eq_of_notMem hs]; omega
    obtain ⟨N, hN, hcardN⟩ := Finset.exists_subset_card_eq hn
    have htN : t ∉ N := fun h ↦ G.notMem_neighborFinset_self t (Finset.mem_of_mem_erase (hN h))
    let B := insert t N
    have hB : B.card = n + 1 := by simp [B, htN, hcardN]
    have hsB : s ∉ B := by
      simp only [B, Finset.mem_insert, not_or]
      exact ⟨hst, fun h ↦ (Finset.notMem_erase _ _) (hN h)⟩
    obtain ⟨F⟩ := exists_fan_of_isVertexConnected hG s B hsB hB.ge
    -- Exactly one leg ends at t; every other leg avoids it.
    let f (i : Fin (n + 1)) : B := ⟨F.endpoint i, F.endpoint_mem i⟩
    have hbij := (Fintype.bijective_iff_injective_and_card f).2
      ⟨fun _ _ h ↦ F.endpoint_injective (congrArg Subtype.val h), by simp [hB]⟩
    obtain ⟨j, hj⟩ := hbij.2 ⟨t, Finset.mem_insert_self ..⟩
    have hjt : F.endpoint j = t := congrArg Subtype.val hj
    have hleg (i) : F.endpoint i = t ∨ G.Adj (F.endpoint i) t ∧ t ∉ (F.path i).val.support := by
      by_cases hi : F.endpoint i = t
      · exact Or.inl hi
      · have hiN : F.endpoint i ∈ N := (Finset.mem_insert.mp (F.endpoint_mem i)).resolve_left hi
        have hadj := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (hN hiN))
        refine Or.inr ⟨hadj.symm, fun ht ↦ ?_⟩
        have hij : i ≠ j := fun h ↦ hi (h ▸ hjt)
        exact hst (F.disjoint i j hij t ht (hjt ▸ (F.path j).val.end_mem_support)).symm
    choose Q hmem hsub using fun i ↦ close_leg (F.path i) (hleg i)
    have hdj : IsInternallyVertexDisjointSTPaths Q := by
      intro i l hil z hzi hzl
      by_cases hz : z = t
      · exact Or.inr hz
      · exact Or.inl (F.disjoint i l hil z ((hsub i z hzi).resolve_left hz)
          ((hsub l z hzl).resolve_left hz))
    -- Distinctness matters: repeating the single-edge path would have no shared interior.
    have heq {i l} (hil : i ≠ l) (h : Q i = Q l) : F.endpoint i = t := by
      rcases hdj i l hil _ (hmem i) (h ▸ hmem i) with ha | ht
      · exact (hsB (ha ▸ F.endpoint_mem i)).elim
      · exact ht
    refine ⟨⟨Q, ?_⟩, hdj⟩
    intro i l h
    by_contra hil
    exact hil (F.endpoint_injective ((heq hil h).trans (heq (Ne.symm hil) h.symm).symm))

-- Two simple paths whose second vertex is the destination are the same single edge.
private lemma support_of_snd_eq_end (p : G.Path s t) (hst : s ≠ t) (h : p.val.snd = t) :
    p.val.support = [s, t] := by
  obtain ⟨w, hsw, q, he⟩ := p.val.exists_eq_cons_of_ne hst
  rw [he, Walk.snd_cons] at h
  subst w
  have hp := p.property
  rw [he, Walk.cons_isPath_iff] at hp
  rw [he, (Walk.isPath_iff_nil.mp hp.1).eq_nil]; rfl

private lemma card_gt_of_independent_paths [Fintype V] (hst : s ≠ t)
    (P : Fin k ↪ G.Path s t) (hP : IsInternallyVertexDisjointSTPaths P) : k < Fintype.card V := by
  classical
  have hn (i) : (P i).val.snd ≠ s :=
    (Walk.adj_snd (p := (P i).val) (Walk.not_nil_of_ne hst)).ne.symm
  let f (i : Fin k) : {v : V // v ≠ s} := ⟨(P i).val.snd, hn i⟩
  have hinj : Function.Injective f := by
    intro i j h
    have hsnd : (P i).val.snd = (P j).val.snd := congrArg Subtype.val h
    by_contra hij
    have ht := (hP i j hij (P i).val.snd ((P i).val.getVert_mem_support 1)
      (by rw [hsnd]; exact (P j).val.getVert_mem_support 1)).resolve_left (hn i)
    apply hij (P.injective (Subtype.ext (Walk.support_injective ?_)))
    rw [support_of_snd_eq_end (P i) hst ht, support_of_snd_eq_end (P j) hst (hsnd ▸ ht)]
  exact lt_of_le_of_lt (by simpa using Fintype.card_le_of_injective f hinj)
    (Fintype.card_subtype_lt (p := fun v ↦ v ≠ s) (x := s) (not_not.mpr rfl))

/-- **Vertex connectivity by independent paths.** For a finite simple graph $G$ with at least two
vertices and a natural number $k$, $G$ is $k$-vertex-connected if and only if every two distinct
vertices $s,t$ are joined by $k$ distinct paths that meet one another only at $s$ and $t$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., §3.3,
  [Theorem 3.3.6(i), p. 76](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=14);
  see also §1.1, p. 2.
- D. Korándi, *Graph Theory 2018 – EPFL – Lecture Notes*, Lecture 9, §2,
  [Theorem 9.56(2), p. 33](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/GT-LectureNotes-1.pdf#page=33),
  for the global characterization. The statement here is restricted to graphs with at least
  two vertices. -/
public theorem isVertexConnected_iff_independent_paths [Fintype V] [Nontrivial V] :
    G.IsVertexConnected k ↔ ∀ s t : V, s ≠ t →
      ∃ P : Fin k ↪ G.Path s t, IsInternallyVertexDisjointSTPaths P := by
  classical
  refine ⟨fun hG _ _ hst ↦ independent_paths_of_connected hG hst, fun h ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := exists_pair_ne V
  obtain ⟨P, hP⟩ := h s t hst
  have hk := card_gt_of_independent_paths hst P hP
  refine ⟨hk, fun S hS ↦ ?_⟩
  have hcomp : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  obtain ⟨x, hx⟩ := hcomp
  have : Nonempty ((↑S : Set V)ᶜ : Set V) := ⟨⟨x, Finset.mem_compl.mp hx⟩⟩
  constructor
  intro a b
  by_cases hab : a.val = b.val
  · exact (Subtype.ext hab) ▸ Reachable.rfl
  obtain ⟨Q, hQ⟩ := h a.val b.val hab
  by_contra hn
  have hits (i) : ∃ x : S, x.val ∈ (Q i).val.support := by
    by_contra! hm
    apply hn
    exact ((Q i).val.induce (↑S : Set V)ᶜ fun z hz hS' ↦ hm ⟨z, hS'⟩ hz).reachable
  choose hit hhit using hits
  have hinj : Function.Injective hit := by
    intro i j e
    by_contra hij
    have he := hQ i j hij _ (hhit i) (e ▸ hhit j)
    exact he.elim (fun ha ↦ a.property (ha ▸ (hit i).property))
      (fun hb ↦ b.property (hb ▸ (hit i).property))
  have : k ≤ S.card := by simpa using Fintype.card_le_of_injective hit hinj
  omega

private lemma edgeReachable_iff_edge_disjoint_paths [Finite V] (hst : s ≠ t) :
    G.IsEdgeReachable k s t ↔ ∃ P : Fin k → G.Path s t, IsEdgeDisjointSTPaths P := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨n, P, C, hP, hC, hcard, hmax, hmin⟩ := menger_edge_max_min (G := G) s t hst
  constructor
  · intro h
    have hkn : k ≤ n := by
      by_contra! hn
      apply hC.2
      apply h
      rw [Set.encard_coe_eq_coe_finsetCard, hcard]
      exact_mod_cast hn
    exact ⟨P ∘ Fin.castLE hkn, fun _ _ hij ↦ hP _ _ ((Fin.castLE_injective hkn).ne hij)⟩
  · rintro ⟨Q, hQ⟩ S hS
    by_contra hn
    -- The local min-cut theorem counts actual edges, even when S contains nonedges.
    let D := (S ∩ G.edgeSet).toFinset
    have hcut : IsSTEdgeCut G s t D := by
      refine ⟨by simp [D], ?_⟩
      simpa only [D, Set.coe_toFinset, ← deleteEdges_eq_inter_edgeSet] using hn
    have hcard : k ≤ S.ncard := calc
      k ≤ n := hmax Q hQ
      _ ≤ D.card := hmin _ hcut
      _ ≤ S.ncard := by
        simpa only [D, Set.toFinset_card, Set.fintypeCard_eq_ncard] using
          (Set.ncard_le_ncard (Set.inter_subset_left (s := S) (t := G.edgeSet)))
    rw [← S.toFinite.cast_ncard_eq] at hS
    exact (not_le_of_gt hS) (mod_cast hcard)

/-- **Edge connectivity by edge-disjoint paths.** For a finite simple graph $G$ with at least two
vertices and a natural number $k$, $G$ is $k$-edge-connected if and only if every two distinct
vertices $s,t$ are joined by $k$ pairwise edge-disjoint paths.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., §3.3,
  [Theorem 3.3.6(ii), p. 76](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=14);
  see also §1.4, p. 12.
- D. Korándi, *Graph Theory 2018 – EPFL – Lecture Notes*, Lecture 9, §2,
  [Theorem 9.56(1), p. 33](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/GT-LectureNotes-1.pdf#page=33),
  for the global characterization. The statement here is restricted to graphs with at least
  two vertices. -/
public theorem isEdgeConnected_iff_edge_disjoint_paths [Finite V] [_hV : Nontrivial V] :
    G.IsEdgeConnected k ↔ ∀ s t : V, s ≠ t →
      ∃ P : Fin k → G.Path s t, IsEdgeDisjointSTPaths P := by
  constructor
  · exact fun h s t hst ↦ (edgeReachable_iff_edge_disjoint_paths hst).mp (h s t)
  · intro h s t
    obtain rfl | hst := eq_or_ne s t
    · exact .rfl
    · exact (edgeReachable_iff_edge_disjoint_paths hst).mpr (h s t hst)

end SimpleGraph
