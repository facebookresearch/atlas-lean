/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.OfFn

/-!
# SAT reduces to feedback vertex set on perfect elimination bipartite graphs

INSTANCE: a perfect elimination bipartite graph `G = (V, E)` and an integer `K`
(ISGCI: "an integer k"; the parent allows `K = 0`).
QUESTION: is there a set `S` of at most `K` vertices such that every cycle of `G` contains a
vertex of `S` (`G - S` is a forest)?

This is FEEDBACK VERTEX SET (`FeedbackVertexSetDefs`, Garey and Johnson [GT7]) restricted to
perfect elimination bipartite graphs, the class of Golumbic and Goss. ISGCI (gc_122): "An edge
`(u,v)` in a bipartite graph `B` is called bisimplicial if `N(u) ∪ N(v)` induces a biclique in
`B`. For an edge ordering `e_1 … e_k` let `S_i` be the set of endpoints of `e_1 … e_i` and
`S_0 = ∅`. `e_1 … e_k` is a perfect edge elimination ordering for a bipartite graph `B = (V,E)`
if `B[V ∖ S_k]` has no edges, and each edge `e_i` is bisimplicial in `B[V ∖ S_{i-1}]`. `B` is
perfect elimination bipartite if it admits a perfect edge elimination ordering." ISGCI lists
FEEDBACK VERTEX SET on this class as NP-complete, citing Liu.

Definitions, for a graph `G` on a vertex type `V` (stated in
`CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartiteDefs`):
* `endpoints es`: the set of endpoints of the edges in the list `es`, so `S_i` is
  `endpoints (es.take i)`;
* `IsBisimplicialIn G W u v`: `u v` is an edge of the induced subgraph `G[W]` (both ends in `W`)
  and every neighbour of `u` in `W` is adjacent to every neighbour of `v` in `W`. In a bipartite
  graph the neighbours of `u` lie on the side of `v` and the neighbours of `v` on the side of `u`,
  so this says exactly that `N(u) ∪ N(v)`, taken in `G[W]`, induces a biclique (both of its sides
  are nonempty, as `v ∈ N(u)` and `u ∈ N(v)`);
* `IsPerfectEdgeEliminationOrdering G es`: each `es[i]` is bisimplicial in `G[V ∖ S_i]` (the
  list is indexed from `0`, so `es[i]` is `e_{i+1}`), and `G[V ∖ S_k]` has no edge;
* `IsPerfectEliminationBipartite G`: `G` is bipartite and admits such an ordering.

The instance, the graph and the question are those of `FeedbackVertexSetDefs`, reused
unchanged: vertex count, edge list on `Fin n` and bound `K`, with `FeedbackVertexSet.Graph` and
`FeedbackVertexSet.FeedbackVertexSetFeasible` (a vertex set of size at most `K` whose complement
induces an acyclic graph). Well-formedness is `FeedbackVertexSetBipartite.WellFormed` (a simple
edge list and Mathlib's `SimpleGraph.IsBipartite`) plus the perfect elimination ordering.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves `satDec_polyManyOneRed_feedbackVertexSetPerfectEliminationBipartite`.
The reduction replaces each source edge by two common neighbors and adds a private leaf
for each source vertex. Four-cycles recover a vertex cover from a feedback vertex set;
leaf edges supply a perfect edge-elimination ordering. The bitstring map uses the canonical
polynomial-time list operations and handles malformed inputs.

Source of the problem:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET;
T. Liu, "Restricted bipartite graphs: comparison and hardness results", Algorithmic Aspects in
Information and Management (AAIM 2014), Lecture Notes in Computer Science 8546 (2014), 241-252,
doi:10.1007/978-3-319-07956-1_22;
M. C. Golumbic and C. F. Goss, "Perfect elimination and chordal bipartite graphs", Journal of
Graph Theory 2 (1978), 155-163, doi:10.1002/jgt.3190020209 (the graph class);
ISGCI (Information System on Graph Classes and their Inclusions), class perfect elimination
bipartite (gc_122), problem Feedback vertex set: NP-complete [Liu 2014].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance Graph)

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private def spokes (n : ℕ) (q : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  [(2 * q.1.1, 2 * n + 2 * q.2), (2 * q.1.2, 2 * n + 2 * q.2),
    (2 * q.1.1, 2 * n + 2 * q.2 + 1), (2 * q.1.2, 2 * n + 2 * q.2 + 1)]

private def edges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).map (fun a => (2 * a, 2 * a + 1)) ++ es.zipIdx.flatMap (spokes n)

private abbrev target (n k : ℕ) (es : List (ℕ × ℕ)) : FeedbackVertexSetInstance :=
  (2 * n + 2 * es.length, edges n es, k)

private theorem mem_edges (n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ edges n es ↔
      (∃ a < n, u = 2 * a ∧ v = 2 * a + 1) ∨
      ∃ e j, (e, j) ∈ es.zipIdx ∧ (u = 2 * e.1 ∨ u = 2 * e.2) ∧
        (v = 2 * n + 2 * j ∨ v = 2 * n + 2 * j + 1) := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq,
    List.mem_flatMap, spokes, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨a, ha, hu, hv⟩ | ⟨⟨e, j⟩, hj, h⟩)
    · exact Or.inl ⟨a, ha, hu.symm, hv.symm⟩
    · right
      refine ⟨e, j, hj, ?_⟩
      rcases h with h | h | h | h <;> rcases h with ⟨hu, hv⟩ <;> simp_all
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨e, j, hj, hu, hv⟩)
    · exact Or.inl ⟨a, ha, rfl, rfl⟩
    · right
      refine ⟨(e, j), hj, ?_⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp

private theorem zip_mem {es : List (ℕ × ℕ)} {e : ℕ × ℕ} {j : ℕ}
    (h : (e, j) ∈ es.zipIdx) : e ∈ es ∧ j < es.length := by
  obtain ⟨i, hi, hh⟩ := List.getElem_of_mem h
  have hi' : i < es.length := by simpa using hi
  have hh' : es[i] = e ∧ i = j := by simpa using hh
  exact ⟨hh'.1 ▸ List.getElem_mem hi', hh'.2 ▸ hi'⟩

private def left (n v : ℕ) : Prop := v < 2 * n ∧ v % 2 = 0

private theorem edge_sides {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {u v : ℕ} (h : (u, v) ∈ edges n es) :
    left n u ∧ ¬ left n v := by
  rcases (mem_edges n es u v).1 h with ⟨a, ha, rfl, rfl⟩ | ⟨e, j, hj, hu, hv⟩
  · simp only [left]
    omega
  · have hh := he e (zip_mem hj).1
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [left] <;> omega

private theorem edges_nodup {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (edges n es).Nodup := by
  unfold edges
  rw [List.nodup_append, List.nodup_flatMap]
  refine ⟨List.Nodup.map (fun a b h => by
    have := congrArg (fun p : ℕ × ℕ => p.1) h
    omega) (List.nodup_range), ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, j⟩ hj
    have hh := he e (zip_mem hj).1
    simp [spokes, Prod.ext_iff]
    omega
  · have hp : es.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      simpa using hij
    apply hp.imp
    rintro ⟨e, i⟩ ⟨f, j⟩ hij
    change (spokes n (e, i)).Disjoint (spokes n (f, j))
    rw [List.disjoint_left]
    intro p hp hq
    simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq] at hq <;> omega
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨⟨e, j⟩, hj, hh⟩ := List.mem_flatMap.1 hb
    have hi' : i < n := List.mem_range.1 hi
    simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> intro h <;>
      have hh := congrArg Prod.snd h <;> dsimp only at hh <;> omega

private theorem target_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : FeedbackVertexSet.WellFormed (target n k es) := by
  refine ⟨edges_nodup he, ?_⟩
  intro e hm
  have hs := edge_sides he hm
  have hb : e.1 < 2 * n + 2 * es.length ∧ e.2 < 2 * n + 2 * es.length := by
    rcases (mem_edges n es e.1 e.2).1 hm with ⟨a, ha, hh, hh'⟩ | ⟨f, j, hj, hu, hv⟩
    · omega
    · have hi := (zip_mem hj).2
      have hf := he f (zip_mem hj).1
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega
  exact ⟨hb.1, hb.2, fun h => hs.2 (h ▸ hs.1), fun h =>
    (edge_sides he h).2 hs.1⟩

private theorem adj_sides {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    {u v : Fin (2 * n + 2 * es.length)} (h : (Graph (target n k es)).Adj u v) :
    (left n u.val ∧ ¬ left n v.val) ∨ (left n v.val ∧ ¬ left n u.val) := by
  change (Cslib.Complexity.Karp.edgeGraph _ (edges n es)).Adj u v at h
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  exact h.2.elim (fun h => Or.inl (edge_sides he h)) (fun h => Or.inr (edge_sides he h))

private theorem leaf_unique {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {a : ℕ} (ha : a < n)
    {u v : Fin (2 * n + 2 * es.length)} (hu : u.val = 2 * a + 1)
    (h : (Graph (target n k es)).Adj u v) : v.val = 2 * a := by
  change (Cslib.Complexity.Karp.edgeGraph _ (edges n es)).Adj u v at h
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · have hh := (edge_sides he h).1
    simp only [left] at hh
    omega
  · rcases (mem_edges n es v.val u.val).1 h with ⟨b, hb, hv, hu'⟩ | ⟨e, j, hj, hv, hu'⟩
    · omega
    · rcases hu' with hu' | hu' <;> omega

private theorem target_bipartite {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (Graph (target n k es)).IsBipartite := by
  classical
  refine ⟨⟨fun v => if left n v.val then (0 : Fin 2) else 1, ?_⟩⟩
  intro u v h
  rcases adj_sides he h with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> simp [hu, hv]

private def order (n : ℕ) (es : List (ℕ × ℕ)) :
    List (Fin (2 * n + 2 * es.length) × Fin (2 * n + 2 * es.length)) :=
  List.ofFn fun a : Fin n => (⟨2 * a.val + 1, by omega⟩, ⟨2 * a.val, by omega⟩)

private theorem target_order {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    IsPerfectEdgeEliminationOrdering (Graph (target n k es)) (order n es) := by
  constructor
  · intro i hi
    have hlen : (order n es).length = n := List.length_ofFn
    have hin : i < n := hlen ▸ hi
    have avoid (v : Fin (2 * n + 2 * es.length))
        (hv : v.val = 2 * i ∨ v.val = 2 * i + 1) :
        v ∉ endpoints ((order n es).take i) := by
      rintro ⟨e, hm, hh⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hm
      simp only [order, List.length_ofFn] at hj
      simp only [order, List.getElem_ofFn] at hh
      rcases hh with hh | hh <;> have hh' := congrArg Fin.val hh <;> dsimp only at hh' <;> omega
    have hget : (order n es)[i] =
        (⟨2 * i + 1, by omega⟩, ⟨2 * i, by omega⟩) := List.getElem_ofFn ..
    rw [hget]
    refine ⟨avoid _ (Or.inr rfl), avoid _ (Or.inl rfl), ?_, ?_⟩
    · change (Cslib.Complexity.Karp.edgeGraph _ (edges n es)).Adj _ _
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr ?_⟩
      exact (mem_edges n es _ _).2 (Or.inl ⟨i, hin, rfl, rfl⟩)
    · intro x hx y hy hux hvy
      have hh := leaf_unique he hin rfl hux
      have hxe : x = (⟨2 * i, by omega⟩ : Fin (2 * n + 2 * es.length)) := Fin.ext hh
      simpa only [hxe] using hvy
  · intro x y hx hy hxy
    have gone (v : Fin (2 * n + 2 * es.length)) (hv : left n v.val) :
        v ∈ endpoints (order n es) := by
      have hn : v.val / 2 < n := by dsimp [left] at hv; omega
      refine ⟨_, List.mem_ofFn.2 ⟨⟨v.val / 2, hn⟩, rfl⟩, Or.inr ?_⟩
      apply Fin.ext
      dsimp only
      dsimp [left] at hv
      omega
    rcases adj_sides he hxy with h | h
    · exact hx (gone x h.1)
    · exact hy (gone y h.1)

private theorem right_unique {V : Type*} {G : SimpleGraph V} (left : V → Prop)
    (hb : ∀ u v, G.Adj u v → (left u ∧ ¬ left v) ∨ (left v ∧ ¬ left u))
    (hu : ∀ u v w, ¬ left u → G.Adj u v → G.Adj u w → v = w) : G.IsAcyclic := by
  classical
  intro v c hc
  rcases hb v c.snd (c.adj_snd hc.not_nil) with h | h
  · let p := c.rotate c.snd (c.getVert_mem_support _)
    have hp : p.IsCycle := hc.rotate (c.getVert_mem_support 1)
    exact hp.snd_ne_penultimate (hu _ _ _ h.2 (p.adj_snd hp.not_nil)
      (p.adj_penultimate hp.not_nil).symm)
  · exact hc.snd_ne_penultimate (hu _ _ _ h.2 (c.adj_snd hc.not_nil)
      (c.adj_penultimate hc.not_nil).symm)

private theorem four_cycle {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic)
    (a b c d : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  apply h p
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · rw [SimpleGraph.Walk.isPath_def]
    simp [p, hac, hbd,
      hab.ne, hbc.ne, hcd.ne, hda.ne, Ne.symm]
  · simp [p]

private theorem zip_eq {es : List (ℕ × ℕ)} {e f : ℕ × ℕ} {j : ℕ}
    (he : (e, j) ∈ es.zipIdx) (hf : (f, j) ∈ es.zipIdx) : e = f := by
  obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem he
  obtain ⟨l, hl, hl'⟩ := List.getElem_of_mem hf
  have hi0 : i < es.length := by simpa using hi
  have hl0 : l < es.length := by simpa using hl
  have he' : es[i] = e ∧ i = j := by simpa using hi'
  have hf' : es[l] = f ∧ l = j := by simpa using hl'
  have hil : i = l := he'.2.trans hf'.2.symm
  subst l
  exact he'.1.symm.trans hf'.1

private theorem feasible_of_cover {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (C : Finset ℕ)
    (hk : C.card ≤ k) (hC : ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C) :
    FeedbackVertexSet.FeedbackVertexSetFeasible (target n k es) := by
  classical
  unfold FeedbackVertexSet.FeedbackVertexSetFeasible
  dsimp only [target]
  let S : Finset (Fin (2 * n + 2 * es.length)) :=
    Finset.univ.filter fun v => left n v.val ∧ v.val / 2 ∈ C
  have hs : S.card ≤ C.card := Finset.card_le_card_of_injOn (fun v => v.val / 2)
    (fun v hv => (Finset.mem_filter.1 hv).2.2) (by
      intro u hu v hv huv
      have hu' := (Finset.mem_filter.1 hu).2.1.2
      have hv' := (Finset.mem_filter.1 hv).2.1.2
      dsimp only at huv hu' hv'
      apply Fin.ext
      omega)
  refine ⟨S, hs.trans hk, ?_⟩
  let V : Set (Fin (2 * n + 2 * es.length)) := ↑(Sᶜ)
  have notC (u : V) {a : ℕ} (ha : a < n) (hu : u.val.val = 2 * a) : a ∉ C := by
    intro hc
    have hm : u.val ∈ S := by
      apply Finset.mem_filter.2
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hu]
      exact ⟨⟨by omega, by omega⟩, by simpa using hc⟩
    have hn : u.val ∉ S := by
      simpa only [V, Finset.mem_coe, Finset.mem_compl] using u.property
    exact hn hm
  have oriented (u v : V) (h : ((Graph (target n k es)).induce V).Adj u v)
      (hu : ¬ left n u.val.val) : (v.val.val, u.val.val) ∈ edges n es := by
    change (Graph (target n k es)).Adj u.val v.val at h
    change (Cslib.Complexity.Karp.edgeGraph _ (edges n es)).Adj u.val v.val at h
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    exact h.2.resolve_left (fun h => hu (edge_sides he h).1)
  change ((Graph (target n k es)).induce V).IsAcyclic
  apply right_unique (fun u : V => left n u.val.val)
    (fun u v h => adj_sides he h)
  intro u v w hu huv huw
  have hv := (mem_edges n es _ _).1 (oriented u v huv hu)
  have hw := (mem_edges n es _ _).1 (oriented u w huw hu)
  apply Subtype.ext
  apply Fin.ext
  rcases hv with ⟨a, ha, hva, hua⟩ | ⟨e, j, hj, hv, huj⟩
  · rcases hw with ⟨b, hb, hwb, hub⟩ | ⟨f, l, hl, hw, hul⟩
    · omega
    · rcases hul with hul | hul <;> omega
  · rcases hw with ⟨b, hb, hwb, hub⟩ | ⟨f, l, hl, hw, hul⟩
    · rcases huj with huj | huj <;> omega
    · have hjl : j = l := by
        rcases huj with huj | huj <;> rcases hul with hul | hul <;> omega
      subst l
      obtain rfl := zip_eq hj hl
      have hh := he e (zip_mem hj).1
      rcases hC e (zip_mem hj).1 with hc | hc
      · have hv' : v.val.val = 2 * e.2 := hv.resolve_left
          (fun h => notC v (hh.1.trans hh.2) h hc)
        have hw' : w.val.val = 2 * e.2 := hw.resolve_left
          (fun h => notC w (hh.1.trans hh.2) h hc)
        exact hv'.trans hw'.symm
      · have hv' : v.val.val = 2 * e.1 := hv.resolve_right (fun h => notC v hh.2 h hc)
        have hw' : w.val.val = 2 * e.1 := hw.resolve_right (fun h => notC w hh.2 h hc)
        exact hv'.trans hw'.symm

private def project (n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if v < 2 * n then v / 2 else ((es[(v - 2 * n) / 2]?).getD (0, 0)).1

private theorem project_original {n a : ℕ} (es : List (ℕ × ℕ)) (ha : a < n) :
    project n es (2 * a) = a := by
  rw [project, ite_eq_left (by omega)]
  omega

private theorem project_dummy {n j : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hj : (e, j) ∈ es.zipIdx) (v : ℕ)
    (hv : v = 2 * n + 2 * j ∨ v = 2 * n + 2 * j + 1) : project n es v = e.1 := by
  obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hj
  have hi0 : i < es.length := by simpa using hi
  have he' : es[i] = e ∧ i = j := by simpa using hi'
  have hdiv : (v - 2 * n) / 2 = i := by rcases hv with hv | hv <;> omega
  have hge : ¬ v < 2 * n := by rcases hv with hv | hv <;> omega
  simp [project, hge, hdiv, List.getElem?_eq_getElem hi0, he'.1]

private theorem cover_of_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (h : FeedbackVertexSet.FeedbackVertexSetFeasible (target n k es)) :
    ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  classical
  unfold FeedbackVertexSet.FeedbackVertexSetFeasible at h
  dsimp only [target] at h
  obtain ⟨S, hk, hforest⟩ := h
  let C := S.image (fun v => project n es v.val)
  refine ⟨C, Finset.card_image_le.trans hk, ?_⟩
  have hit (v : Fin (2 * n + 2 * es.length)) (hv : v ∈ S) : project n es v.val ∈ C :=
    Finset.mem_image.2 ⟨v, hv, rfl⟩
  intro e hm
  have hh := he e hm
  obtain ⟨j, hj⟩ : ∃ j, (e, j) ∈ es.zipIdx := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hm := List.getElem_mem (l := es.zipIdx) (n := j) (by simpa using hj)
    exact ⟨j, by simpa using hm⟩
  have hj' := (zip_mem hj).2
  let a : Fin (2 * n + 2 * es.length) := ⟨2 * e.1, by omega⟩
  let b : Fin (2 * n + 2 * es.length) := ⟨2 * n + 2 * j, by omega⟩
  let c : Fin (2 * n + 2 * es.length) := ⟨2 * e.2, by omega⟩
  let d : Fin (2 * n + 2 * es.length) := ⟨2 * n + 2 * j + 1, by omega⟩
  by_cases ha : a ∈ S
  · exact Or.inl (by simpa only [a, project_original es (hh.1.trans hh.2)] using hit a ha)
  by_cases hc : c ∈ S
  · exact Or.inr (by simpa only [c, project_original es hh.2] using hit c hc)
  by_cases hb : b ∈ S
  · exact Or.inl (by simpa only [b, project_dummy hj _ (Or.inl rfl)] using hit b hb)
  by_cases hd : d ∈ S
  · exact Or.inl (by simpa only [d, project_dummy hj _ (Or.inr rfl)] using hit d hd)
  let V : Set (Fin (2 * n + 2 * es.length)) := ↑(Sᶜ)
  let a' : V := ⟨a, by simpa [V] using ha⟩
  let b' : V := ⟨b, by simpa [V] using hb⟩
  let c' : V := ⟨c, by simpa [V] using hc⟩
  let d' : V := ⟨d, by simpa [V] using hd⟩
  have adj (u v : V) (hu : u.val.val = 2 * e.1 ∨ u.val.val = 2 * e.2)
      (hv : v.val.val = 2 * n + 2 * j ∨ v.val.val = 2 * n + 2 * j + 1) :
      ((Graph (target n k es)).induce V).Adj u v := by
    change (Cslib.Complexity.Karp.edgeGraph _ (edges n es)).Adj u.val v.val
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨by intro h; have := congrArg (fun v => v.val) h
               rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega,
      Or.inl ((mem_edges n es _ _).2 (Or.inr ⟨e, j, hj, hu, hv⟩))⟩
  change ((Graph (target n k es)).induce V).IsAcyclic at hforest
  exact (four_cycle hforest a' b' c' d' (adj _ _ (Or.inl rfl) (Or.inl rfl))
    (adj _ _ (Or.inr rfl) (Or.inl rfl)).symm (adj _ _ (Or.inr rfl) (Or.inr rfl))
    (adj _ _ (Or.inl rfl) (Or.inr rfl)).symm
    (by intro h; have := congrArg (fun u : V => u.val.val) h; dsimp [a', c', a, c] at this; omega)
    (by
      intro h
      have := congrArg (fun u : V => u.val.val) h
      dsimp [b', d', b, d] at this
      omega)).elim

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits)

private theorem cover_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (s : Finset (Fin n)) (C : Finset ℕ) (hs : ∀ v : Fin n, v ∈ s ↔ v.val ∈ C) :
    (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
      ∀ e ∈ edgesOfBits n bits, e.1 ∈ C ∨ e.2 ∈ C := by
  constructor
  · intro h e he
    have hh := Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edge_increasing he
    let u : Fin n := ⟨e.1, hh.1.trans hh.2⟩
    let v : Fin n := ⟨e.2, hh.2⟩
    have huv : (toGraph n bits).Adj u v := ⟨by
      intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega,
      (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.mem_edges hb hh.1 hh.2).1 he⟩
    exact (h huv).imp ((hs u).1) ((hs v).1)
  · intro h u v huv
    have hne : u.val ≠ v.val := fun h => huv.1 (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have he := (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.mem_edges
        hb hlt v.isLt).2 huv.2
      exact (h _ he).imp ((hs u).2) ((hs v).2)
    · have he := (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.mem_edges
        hb hlt u.isLt).2 huv.symm.2
      exact (h _ he).symm.imp ((hs u).2) ((hs v).2)

private theorem accepts_target {n k N : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) (hn : n ≤ N) :
    vertexCoverDec (encodeKG k n bits) = feedbackVertexSetPerfectEliminationBipartiteDec
      (bitEncode (target N k (edgesOfBits n bits))) := by
  classical
  have he : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < N := by
    intro e he
    have hh := Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edge_increasing he
    exact ⟨hh.1, hh.2.trans_le hn⟩
  have hw : WellFormed (target N k (edgesOfBits n bits)) :=
    ⟨⟨target_wellFormed he, target_bipartite he⟩, target_bipartite he, _, target_order he⟩
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right hw]
  constructor
  · rintro ⟨s, hsk, hc⟩
    exact feasible_of_cover he (s.image Fin.val) (Finset.card_image_le.trans hsk.le)
      ((cover_iff hb s _ (fun v => by simp [Fin.val_inj])).1 hc)
  · intro hf
    obtain ⟨C, hC, hc⟩ := cover_of_feasible he hf
    let s := C.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hs : s.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hC
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    have hc' := (cover_iff hb s C (fun _ => Finset.mem_preimage)).2 hc
    exact ⟨t, ht, fun u v h => (hc' h).imp (@hst u) (@hst v)⟩

private abbrev Input := List Bool × (ℕ × List (ℕ × ℕ) × ℕ × ℕ)

private def bad : FeedbackVertexSetInstance := (1, [(0, 0)], 0)

private def assemble (p : Input) : FeedbackVertexSetInstance :=
  if p.2.2.2.1 ≤ p.2.1 then target p.1.length p.2.2.2.1 p.2.2.1 else bad

set_option maxHeartbeats 1200000 in
-- The nested list combinators require a larger elaboration budget.
private theorem poly_target :
    PolyRaw (fun p : List Bool × (List (ℕ × ℕ) × ℕ) => target p.1.length p.2.2 p.2.1) := by
  let A := List Bool × (List (ℕ × ℕ) × ℕ)
  have hn : PolyRaw (fun p : A => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw (fun p : A => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw (fun p : A => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hd : PolyRaw (fun p : A => 2 * p.1.length) :=
    (hn.pair hn).comp BinaryNatArith.natAdd_raw |>.congr (fun p => by simp [two_mul])
  have hl : PolyRaw (fun p : A => 2 * p.2.1.length) :=
    ((he.comp PolyRaw.length).pair (he.comp PolyRaw.length)).comp BinaryNatArith.natAdd_raw
      |>.congr (fun p => by simp [two_mul])
  have hc : PolyRaw (fun p : A => 2 * p.1.length + 2 * p.2.1.length) :=
    (hd.pair hl).comp BinaryNatArith.natAdd_raw
  have ha : PolyRaw (fun p : A × ℕ => 2 * p.2) :=
    (PolyRaw.snd.pair PolyRaw.snd).comp BinaryNatArith.natAdd_raw
      |>.congr (fun p => by simp [two_mul])
  have hleaves := PolyRaw.listMap (f := fun _ a => (2 * a, 2 * a + 1))
    (PolyRaw.fst.comp PolyRaw.rangeLength) (ha.pair (ha.comp PolyRaw.succ))
  let B := A × ((ℕ × ℕ) × ℕ)
  have hu : PolyRaw (fun p : B => p.2.1.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.fst
  have hv : PolyRaw (fun p : B => p.2.1.2) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.snd
  have hj : PolyRaw (fun p : B => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hdu := (hu.pair hu).comp BinaryNatArith.natAdd_raw
  have hdv := (hv.pair hv).comp BinaryNatArith.natAdd_raw
  have hdj := (hj.pair hj).comp BinaryNatArith.natAdd_raw
  have hb := ((PolyRaw.fst.comp hd).pair hdj).comp BinaryNatArith.natAdd_raw
  have hb' := hb.comp PolyRaw.succ
  have hg : PolyRaw (fun p : B => spokes p.1.1.length p.2) := by
    convert PolyRaw.cons (hdu.pair hb) (PolyRaw.cons (hdv.pair hb)
      (PolyRaw.cons (hdu.pair hb') (PolyRaw.singleton (hdv.pair hb')))) using 1
    simp only [spokes, two_mul]
  have he' := PolyRaw.append hleaves
    (PolyRaw.listFlatMapIdx (f := fun p q => spokes p.1.length q) he hg)
  exact hc.pair (he'.pair hk)

private theorem poly_assemble : PolyRaw assemble := by
  have hp : PolyRaw (fun p : Input => (p.1, p.2.2.1, p.2.2.2.1)) :=
    PolyRaw.fst.pair ((PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)).pair
      (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))))
  have hk : PolyRaw (fun p : Input => p.2.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hn : PolyRaw (fun p : Input => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  exact (PolyRaw.ite ((hk.pair hn).comp BinaryNatArith.natLe_raw)
    (hp.comp poly_target) (PolyRaw.const bad)).congr (fun p => by simp [assemble])

private def decoded : List Bool → FeedbackVertexSetInstance :=
  fun x => (bitDecode (α := Input) x).elim bad assemble

private theorem poly_decoded : IsPolyTime decoded := by
  have hn := polyCanonical_nat
  have hp := polyCanonical_prod hn hn
  have hl := polyCanonical_list hp
  have hb := polyCanonical_list polyCanonical_bool
  have dn := FrameLoop.polyDecodable_nat
  have dp := FrameLoop.polyDecodable_prod dn dn
  have dl := FrameLoop.polyDecodable_list dp
  have db := FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool
  exact PolyRaw.decodeElim
    (polyCanonical_prod hb (polyCanonical_prod hn (polyCanonical_prod hl hp)))
    (FrameLoop.polyDecodable_prod db (FrameLoop.polyDecodable_prod dn
      (FrameLoop.polyDecodable_prod dl dp))) poly_assemble bad

private def build (x : List Bool) : List Bool :=
  bitEncode (decoded (delimit (bitEncode x) ++
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest x))

private theorem poly_build : IsPolyTime build := by
  have hp := FrameLoop.polyPack
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool))
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  exact (hp.comp poly_decoded).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem bad_rejected : feedbackVertexSetPerfectEliminationBipartiteDec
    (bitEncode bad) = false := by
  classical
  simp [feedbackVertexSetPerfectEliminationBipartiteDec, bitDecode_bitEncode, bad, WellFormed,
    FeedbackVertexSetBipartite.WellFormed, FeedbackVertexSet.WellFormed]

private theorem decode_missing (x : List Bool) :
    bitDecode (α := Input) (delimit (bitEncode x) ++ []) = none := by
  cases hd : bitDecode (α := Input) (delimit (bitEncode x) ++ []) with
  | none => rfl
  | some q =>
    obtain ⟨a, b⟩ := q
    have hb := (FrameLoop.decode_pair_fields hd).2
    simp only [FrameLoop.afterFrame_delimit] at hb
    obtain ⟨p, r, hr, _, _⟩ := decoded_pair_parts hb
    have hl := congrArg List.length hr
    simp only [List.length_nil, List.length_append, length_delimit] at hl
    omega

private theorem build_correct (k n : ℕ) (bits : List Bool) :
    vertexCoverDec (encodeKG k n bits) =
      feedbackVertexSetPerfectEliminationBipartiteDec (build (encodeKG k n bits)) := by
  classical
  let x := encodeKG k n bits
  have hn : n ≤ x.length := by simp [x, encodeKG]; omega
  by_cases hb : bits.length = (pairs n).length
  · have ht : Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest x =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
      simp [x, Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest,
        decodeKG_encodeKG, hb]
    have hp : delimit (bitEncode x) ++ bitEncode (n, edgesOfBits n bits, k, k.choose 2) =
        bitEncode ((x, n, edgesOfBits n bits, k, k.choose 2) : Input) := rfl
    change _ = feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode (decoded _))
    rw [ht, hp, decoded, bitDecode_bitEncode]
    change _ = feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode (assemble _))
    by_cases hk : k ≤ n
    · simp only [assemble, hk, ↓reduceIte]
      exact accepts_target hb hk hn
    · simp only [assemble, hk, ↓reduceIte, bad_rejected]
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, hsk, _⟩
      exact hk (hsk ▸ (by simpa using Finset.card_le_univ s))
  · have ht : Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest x = [] :=
      by simp [x, Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest,
        decodeKG_encodeKG, hb]
    change _ = feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode (decoded _))
    rw [ht, decoded, decode_missing]
    change _ = feedbackVertexSetPerfectEliminationBipartiteDec (bitEncode bad)
    rw [bad_rejected, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact fun h => hb h.1

/-- **SAT reduces to FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Liu (2014). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetPerfectEliminationBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetPerfectEliminationBipartiteDec
 := by
  refine ⟨build ∘ isToVc ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp poly_build)), ?_⟩
  intro x
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique,
    cliqueDec_eq_indSetDec_flipKG, indSetDec_eq_vertexCoverDec_isToVc]
  generalize flipKG (reduceClique x) = y
  cases hd : decodeKG y with
  | none => simpa only [isToVc, hd, noKG] using build_correct 1 0 []
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    simp only [isToVc, hd]
    split_ifs
    · exact build_correct (n - k) n bits
    · exact build_correct 1 0 []

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
