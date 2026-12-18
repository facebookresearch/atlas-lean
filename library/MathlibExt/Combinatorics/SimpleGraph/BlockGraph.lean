/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite

/-!
# Blocks, cut vertices and their incidence tree

To recognize a block, first ask whether its surviving vertices can be joined in the ambient
graph after a single deletion. A maximal set with this property contains every simple path
between its vertices, so those connections can in fact be made inside the set. At a vertex
shared by two blocks, deleting the vertex separates their remaining vertices. This separates
the ends of the corresponding incidence edge as well.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **Cut vertex.** A vertex $v$ is a cut vertex if some two other vertices can be joined in $G$
but cannot be joined after $v$ is removed.

Source: F. Harary, *A Characterization of Block-Graphs*, [§1, pp. 1–2](https://doi.org/10.4153/CMB-1963-001-x).
Harary tests whether deleting the vertex disconnects its own component in a finite graph.
Here the test uses two surviving vertices that were reachable before deletion, and the
definition is also used without a finiteness assumption.
-/
@[expose] public def IsCutVertex (v : V) : Prop :=
  ∃ x y : ↥({v}ᶜ : Set V), G.Reachable x.val y.val ∧ ¬ (G.induce {v}ᶜ).Reachable x y

/-- **Vertex set of a block.** A block is represented by a nonempty set of vertices maximal
under inclusion subject to the following condition: any two remaining vertices can be joined
inside the set after deleting at most one vertex.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §3.1, p. 64,
[Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=2).
Diestel defines a block as a maximal connected subgraph without a cutvertex; the condition
here describes the vertex sets of these subgraphs.
-/
@[expose] public def IsBlockSet (S : Set V) : Prop :=
  Maximal (fun B : Set V => B.Nonempty ∧ ∀ D : Set V, D.Subsingleton →
    (G.induce (B \ D)).Preconnected) S

/-- **Block–cutvertex graph.** One class of vertices consists of the cut vertices of $G$ and the
other consists of its blocks. A cut vertex is adjacent to exactly the blocks that contain it;
there are no edges within either class.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §3.1, p. 65,
[Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=3).
-/
@[expose] public def blockCutGraph :
    SimpleGraph ({v // G.IsCutVertex v} ⊕ {B // G.IsBlockSet B}) where
  Adj
    | .inl v, .inr B | .inr B, .inl v => v.val ∈ B.val
    | _, _ => False
  symm := ⟨by rintro (a | A) (b | B) <;> exact id⟩
  loopless := ⟨by rintro (a | A) <;> exact id⟩

namespace BlockCut

-- An ambient walk constrained to an allowed vertex set, with endpoints of the original type.
private def Within (T : Set V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ T

variable {G} {T S B C : Set V} {x y z : V}

private lemma Within.refl (hx : x ∈ T) : Within G T x x := ⟨.nil, by simpa⟩

private lemma Within.symm (h : Within G T x y) : Within G T y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

private lemma Within.trans (h : Within G T x y) (h' : Within G T y z) : Within G T x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, fun v hv => ((p.mem_support_append_iff q).mp hv).elim (hp v) (hq v)⟩

private lemma Within.ends (h : Within G T x y) : x ∈ T ∧ y ∈ T := by
  obtain ⟨p, hp⟩ := h
  exact ⟨hp _ p.start_mem_support, hp _ p.end_mem_support⟩

set_option backward.isDefEq.respectTransparency false in
private lemma within_iff (hx : x ∈ T) (hy : y ∈ T) :
    Within G T x y ↔ (G.induce T).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    exact (p.induce T hp).reachable
  · rintro ⟨p⟩
    refine ⟨p.map (Embedding.induce T).toHom, fun z hz => ?_⟩
    rw [p.support_map (Embedding.induce T).toHom] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.property

-- Every pair survives any deletion that misses the pair; the joining walk may leave B.
private def Coherent (G : SimpleGraph V) (B : Set V) : Prop :=
  B.Nonempty ∧ ∀ D : Set V, D.Subsingleton → ∀ x ∈ B \ D, ∀ y ∈ B \ D, Within G Dᶜ x y

private lemma coherent_singleton (v : V) : Coherent G {v} := by
  refine ⟨⟨v, rfl⟩, fun D _ a ha b hb => ?_⟩
  obtain rfl : a = v := ha.1
  obtain rfl : b = a := hb.1
  exact Within.refl ha.2

private lemma coherent_union (hB : Coherent G B) (hC : Coherent G C)
    (h : ∀ D : Set V, D.Subsingleton → ∀ x ∈ B \ D, ∀ y ∈ C \ D, Within G Dᶜ x y) :
    Coherent G (B ∪ C) := by
  refine ⟨hB.1.mono Set.subset_union_left, fun D hd x hx y hy => ?_⟩
  rcases hx.1 with hxB | hxC <;> rcases hy.1 with hyB | hyC
  · exact hB.2 D hd x ⟨hxB, hx.2⟩ y ⟨hyB, hy.2⟩
  · exact h D hd x ⟨hxB, hx.2⟩ y ⟨hyC, hy.2⟩
  · exact (h D hd y ⟨hyB, hy.2⟩ x ⟨hxC, hx.2⟩).symm
  · exact hC.2 D hd x ⟨hxC, hx.2⟩ y ⟨hyC, hy.2⟩

private lemma coherent_edge (h : G.Adj x y) : Coherent G ({x} ∪ {y}) := by
  apply coherent_union (coherent_singleton _) (coherent_singleton _)
  intro D _ a ha b hb
  obtain rfl : a = x := ha.1
  obtain rfl : b = y := hb.1
  refine ⟨h.toWalk, fun v hv => ?_⟩
  rw [h.support_toWalk] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ha.2
  · exact (List.mem_singleton.mp hv) ▸ hb.2

-- At any vertex of a simple path outside D, at least one half of the path avoids D.
private lemma reaches_end (p : G.Walk x y) (hp : p.IsPath) (hz : z ∈ p.support)
    (D : Set V) (hd : D.Subsingleton) (hzD : z ∉ D) : Within G Dᶜ z x ∨ Within G Dᶜ z y := by
  obtain ⟨q, r, hqr⟩ := p.mem_support_iff_exists_append.mp hz
  subst p
  by_cases h : ∀ u ∈ q.support, u ∉ D
  · exact Or.inl (Within.symm ⟨q, h⟩)
  · push Not at h
    obtain ⟨u, hu, huD⟩ := h
    refine Or.inr ⟨r, fun v hv hvD => ?_⟩
    have huv := hd huD hvD
    exact hp.ne_of_mem_support_of_append (fun he => hzD (he ▸ hvD)) hu hv huv

private lemma path_subset (hB : Maximal (Coherent G) B) (hx : x ∈ B) (hy : y ∈ B)
    (p : G.Walk x y) (hp : p.IsPath) (hz : z ∈ p.support) : z ∈ B := by
  have hu : Coherent G (B ∪ {z}) := by
    apply coherent_union hB.1 (coherent_singleton _)
    intro D hd u hu v hv
    obtain rfl : v = z := hv.1
    rcases reaches_end p hp hz D hd hv.2 with h | h
    · exact (hB.1.2 D hd _ hu _ ⟨hx, h.ends.2⟩).trans h.symm
    · exact (hB.1.2 D hd _ hu _ ⟨hy, h.ends.2⟩).trans h.symm
  exact hB.2 hu Set.subset_union_left (Or.inr rfl)

private lemma internal_of_maximal (hB : Maximal (Coherent G) B) : B.Nonempty ∧
    ∀ D : Set V, D.Subsingleton → (G.induce (B \ D)).Preconnected := by
  classical
  refine ⟨hB.1.1, fun D hd x y => ?_⟩
  obtain ⟨p, hp⟩ := hB.1.2 D hd _ x.property _ y.property
  let q := p.toPath
  apply (within_iff x.property y.property).mp
  exact ⟨q.val, fun z hz => ⟨path_subset hB x.property.1 y.property.1 q.val q.property hz,
    hp _ (p.support_toPath_subset_support hz)⟩⟩

private lemma coherent_of_internal (hB : B.Nonempty ∧
    ∀ D : Set V, D.Subsingleton → (G.induce (B \ D)).Preconnected) : Coherent G B := by
  refine ⟨hB.1, fun D hd x hx y hy => ?_⟩
  obtain ⟨p, hp⟩ := (within_iff hx hy).mpr (hB.2 D hd ⟨x, hx⟩ ⟨y, hy⟩)
  exact ⟨p, fun z hz => (hp z hz).2⟩

private lemma block_iff [Finite V] : G.IsBlockSet B ↔ Maximal (Coherent G) B := by
  constructor
  · intro h
    refine ⟨coherent_of_internal h.1, fun C hc hBC => ?_⟩
    obtain ⟨T, hCT, hT⟩ := Finite.exists_le_maximal hc
    exact hCT.trans (h.2 (internal_of_maximal hT) (hBC.trans hCT))
  · intro h
    exact ⟨internal_of_maximal h, fun C hc hBC => h.2 (coherent_of_internal hc) hBC⟩

variable [Finite V]

private lemma block_containing {U : Set V} (h : Coherent G U) :
    ∃ B, G.IsBlockSet B ∧ U ⊆ B := by
  obtain ⟨B, hUB, hm⟩ := Finite.exists_le_maximal h
  exact ⟨B, block_iff.mpr hm, hUB⟩

-- If the two blocks could communicate without their common vertex, their union would
-- satisfy the ambient criterion for every deletion, contradicting maximality.
private lemma apart (hB : G.IsBlockSet B) (hC : G.IsBlockSet C) (hne : B ≠ C)
    {a : V} (haB : a ∈ B) (haC : a ∈ C) (hx : x ∈ B) (hy : y ∈ C) :
    ¬ Within G {a}ᶜ x y := by
  intro hxy
  have mB := block_iff.mp hB
  have mC := block_iff.mp hC
  have hu : Coherent G (B ∪ C) := by
    apply coherent_union mB.1 mC.1
    intro D hd b hb c hc
    by_cases ha : a ∈ D
    · obtain rfl := hd.eq_singleton_of_mem ha
      exact (mB.1.2 _ hd _ hb _ ⟨hx, hxy.ends.1⟩).trans
        (hxy.trans (mC.1.2 _ hd _ ⟨hy, hxy.ends.2⟩ _ hc))
    · exact (mB.1.2 _ hd _ hb _ ⟨haB, ha⟩).trans (mC.1.2 _ hd _ ⟨haC, ha⟩ _ hc)
  exact hne ((mB.eq_of_subset hu Set.subset_union_left).trans
    (mC.eq_of_subset hu Set.subset_union_right).symm)

private lemma cut_of_shared (hB : G.IsBlockSet B) (hC : G.IsBlockSet C) (hne : B ≠ C)
    (hxB : x ∈ B) (hxC : x ∈ C) : G.IsCutVertex x := by
  have h₁ : ¬ B ⊆ C := fun h => hne (hB.eq_of_subset hC.1 h)
  have h₂ : ¬ C ⊆ B := fun h => hne (hC.eq_of_subset hB.1 h).symm
  obtain ⟨a, ha, hac⟩ := Set.not_subset.mp h₁
  obtain ⟨b, hb, hbc⟩ := Set.not_subset.mp h₂
  have ha' : a ≠ x := fun e => hac (e ▸ hxC)
  have hb' : b ≠ x := fun e => hbc (e ▸ hxB)
  refine ⟨⟨a, ha'⟩, ⟨b, hb'⟩, ?_, fun h => apart hB hC hne hxB hxC ha hb
    ((within_iff (T := {x}ᶜ) ha' hb').mpr h)⟩
  obtain ⟨p, _⟩ := (block_iff.mp hB).1.2 ∅ Set.subsingleton_empty _ ⟨ha, by simp⟩ _ ⟨hxB, by simp⟩
  obtain ⟨q, _⟩ := (block_iff.mp hC).1.2 ∅ Set.subsingleton_empty _ ⟨hxC, by simp⟩ _ ⟨hb, by simp⟩
  exact (p.append q).reachable

end BlockCut

variable {G} in
open BlockCut in
/-- **Cut vertices as articulation points.** Let $V$ be a set, let $G$ be a simple graph on $V$,
that is, an undirected graph with vertex set $V$ and no loops or multiple edges, and let
$a \in V$. A walk in $G$ from a vertex $v$ to a vertex $w$ is a finite sequence
$u_0, u_1, \dots, u_n$ of vertices, with $n \ge 0$, $u_0 = v$ and $u_n = w$, in which $u_{i-1}$
and $u_i$ are adjacent in $G$ for $1 \le i \le n$; it passes through $a$ when $a$ is one of the
vertices $u_i$. Then the following two conditions are equivalent.

1. The vertex $a$ is a cut vertex of $G$: there are vertices $x$ and $y$ of $G$, both different
   from $a$, such that $G$ has a walk from $x$ to $y$ but the graph obtained from $G$ by deleting
   $a$ and the edges at $a$ has no walk from $x$ to $y$.
2. The vertex $a$ is an articulation point of $G$: there are vertices $v$ and $w$ of $G$ such that
   $v$, $w$ and $a$ are pairwise distinct, $G$ has a walk from $v$ to $w$, and every walk in $G$
   from $v$ to $w$ passes through $a$.

Source: derived here, after [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell
University TR 73-165, April 1973 (§3, pp. 5–6: finite graphs, paths and
cutnodes)][hopcroft1973planarity] and [J. E. Hopcroft and R. E. Tarjan, *Dividing a Graph into
Triconnected Components*, Cornell University TR 74-197, February 1974 (pp. 4–5: paths, and
articulation points of connected multigraphs)][hopcroft1974triconnected].
-/
public theorem isCutVertex_iff_exists_forall_mem_support {a : V} :
    G.IsCutVertex a ↔ ∃ v w : V, v ≠ w ∧ v ≠ a ∧ w ≠ a ∧ G.Reachable v w ∧
      ∀ p : G.Walk v w, a ∈ p.support := by
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩, hvw, hnot⟩
    refine ⟨v, w, ?_, hv, hw, hvw, fun p => ?_⟩
    · rintro rfl
      exact hnot (Reachable.refl _)
    · by_contra ha
      exact hnot ((within_iff hv hw).mp ⟨p, fun z hz hza => ha (hza ▸ hz)⟩)
  · rintro ⟨v, w, -, hv, hw, hvw, hall⟩
    refine ⟨⟨v, hv⟩, ⟨w, hw⟩, hvw, fun h => ?_⟩
    obtain ⟨p, hp⟩ := (within_iff hv hw).mpr h
    exact hp a (hall p) rfl

variable {G} in
open BlockCut in
/-- **Intersection of two different blocks.** In a finite simple graph $G$, two distinct blocks
have at most one vertex in common. Any vertex that belongs to both is a cut vertex of $G$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §3.1, p. 64,
[Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=2).
-/
public theorem IsBlockSet.inter_subsingleton_and_isCutVertex [Finite V] {B C : Set V}
    (hB : G.IsBlockSet B) (hC : G.IsBlockSet C) (hne : B ≠ C) :
    (B ∩ C).Subsingleton ∧ ∀ v ∈ B ∩ C, G.IsCutVertex v := by
  refine ⟨fun x hx y hy => ?_, fun v hv => cut_of_shared hB hC hne hv.1 hv.2⟩
  by_contra h
  exact apart hB hC hne hx.1 hx.2 hy.1 hy.2 (Within.refl (fun e => h (Eq.symm e)))

variable {G} in
open BlockCut in
/-- **Unique block containing an edge.** If $x$ and $y$ are adjacent vertices in a finite simple
graph, exactly one block has both vertices in its vertex set.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §3.1, p. 64,
[Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=2).
-/
public theorem Adj.existsUnique_blockSet [Finite V] {x y : V} (h : G.Adj x y) :
    ∃! B : Set V, G.IsBlockSet B ∧ x ∈ B ∧ y ∈ B := by
  obtain ⟨B, hB, ht⟩ := block_containing (coherent_edge h)
  have hx : x ∈ B := ht (Or.inl rfl)
  have hy : y ∈ B := ht (Or.inr rfl)
  refine ⟨B, ⟨hB, hx, hy⟩, fun C ⟨hC, hCx, hCy⟩ => ?_⟩
  by_contra hne
  exact h.ne ((hC.inter_subsingleton_and_isCutVertex hB hne).1 ⟨hCx, hx⟩ ⟨hCy, hy⟩)

namespace BlockCut

variable {G} [Finite V]

private lemma incident_reachable (B C : {S // G.IsBlockSet S}) {v : V}
    (hb : v ∈ B.val) (hc : v ∈ C.val) : G.blockCutGraph.Reachable (.inr B) (.inr C) := by
  by_cases h : B = C
  · subst C; rfl
  have hv := cut_of_shared B.property C.property (fun e => h (Subtype.ext e)) hb hc
  let x : {w // G.IsCutVertex w} := ⟨v, hv⟩
  exact (show G.blockCutGraph.Adj (.inr B) (.inl x) from hb).reachable.trans
    (show G.blockCutGraph.Adj (.inl x) (.inr C) from hc).reachable

private lemma incidence_connected (hg : G.Connected) : G.blockCutGraph.Connected := by
  classical
  have cover (v : V) : ∃ B : {S // G.IsBlockSet S}, v ∈ B.val := by
    obtain ⟨S, hs, hv⟩ := block_containing (G := G) (coherent_singleton v)
    exact ⟨⟨S, hs⟩, hv rfl⟩
  choose home hhome using cover
  have step {x y} (h : G.Adj x y) : G.blockCutGraph.Reachable (.inr (home x)) (.inr (home y)) := by
    obtain ⟨S, hs, hS⟩ := block_containing (coherent_edge h)
    let B : {T // G.IsBlockSet T} := ⟨S, hs⟩
    exact (incident_reachable (home x) B (hhome x) (hS (Or.inl rfl))).trans
      (incident_reachable B (home y) (hS (Or.inr rfl)) (hhome y))
  have liftPath {x y : V} (p : G.Walk x y) :
      G.blockCutGraph.Reachable (.inr (home x)) (.inr (home y)) := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  obtain ⟨r⟩ := hg.nonempty
  apply G.blockCutGraph.connected_iff_exists_forall_reachable.mpr
  refine ⟨.inr (home r), ?_⟩
  rintro (v | B)
  · exact (liftPath (hg r v.val).some).trans
      (show G.blockCutGraph.Adj (.inr (home v.val)) (.inl v) from hhome v.val).reachable
  · obtain ⟨v, hv⟩ := B.property.1.1
    exact (liftPath (hg r v).some).trans (incident_reachable _ B (hhome v) hv)

-- Remove one incidence edge aB. Mark precisely the vertices and blocks on the B side:
-- a vertex is marked if it can reach B without a, and a block is marked if it contains
-- such a vertex or is B itself. Every remaining incidence edge preserves the mark.
private lemma incident_isBridge (a : {v // G.IsCutVertex v}) (B : {S // G.IsBlockSet S})
    (ha : a.val ∈ B.val) : G.blockCutGraph.IsBridge s(Sum.inl a, Sum.inr B) := by
  classical
  let seen (x : V) := ∃ y ∈ B.val, Within G {a.val}ᶜ y x
  let side : {v // G.IsCutVertex v} ⊕ {S // G.IsBlockSet S} → Prop
    | .inl v => seen v.val
    | .inr C => C = B ∨ ∃ x ∈ C.val, seen x
  have step (v : {w // G.IsCutVertex w}) (C : {S // G.IsBlockSet S}) (hv : v.val ∈ C.val)
      (he : ¬ (v = a ∧ C = B)) : side (.inl v) ↔ side (.inr C) := by
    change seen v.val ↔ C = B ∨ ∃ x ∈ C.val, seen x
    refine ⟨fun hs => Or.inr ⟨_, hv, hs⟩, ?_⟩
    rintro (rfl | ⟨x, hx, y, hy, h⟩)
    · exact ⟨_, hv, Within.refl (fun e => he ⟨Subtype.ext e, rfl⟩)⟩
    · by_cases hva : v = a
      · subst v
        exact (apart B.property C.property (fun e => he ⟨rfl, Subtype.ext e.symm⟩)
          ha hv hy hx h).elim
      · have hv' : v.val ≠ a.val := fun e => hva (Subtype.ext e)
        exact ⟨y, hy, h.trans ((block_iff.mp C.property).1.2 {a.val} Set.subsingleton_singleton
          x ⟨hx, h.ends.2⟩ v.val ⟨hv, hv'⟩)⟩
  let F := G.blockCutGraph.deleteEdges {s(Sum.inl a, Sum.inr B)}
  have same {u v} (h : F.Adj u v) : side u ↔ side v := by
    have h' := deleteEdges_adj.mp h
    rcases u with c | C <;> rcases v with d | D
    · exact False.elim h'.1
    · apply step c D h'.1
      rintro ⟨rfl, rfl⟩
      exact h'.2 rfl
    · refine (step d C h'.1 ?_).symm
      rintro ⟨rfl, rfl⟩
      exact h'.2 (Sym2.eq_swap ..)
    · exact False.elim h'.1
  have walk {u v} (p : F.Walk u v) : side u ↔ side v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (same h).trans ih
  intro h
  have hside : side (.inl a) := (walk h.some).mpr (Or.inl rfl)
  obtain ⟨_, _, havoid⟩ := hside
  exact havoid.ends.2 rfl

end BlockCut

variable {G} in
open BlockCut in
/-- **Block–cutvertex tree.** If a finite simple graph $G$ is connected, then the incidence graph
of its cut vertices and its blocks is connected and has no cycle.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Lemma 3.1.4, p. 66,
[Chapter 3](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch3.pdf#page=4).
-/
public theorem Connected.isTree_blockCutGraph [Finite V] (hg : G.Connected) :
    G.blockCutGraph.IsTree := by
  refine ⟨incidence_connected hg, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro (a | B) (b | C) h
  · exact False.elim h
  · exact incident_isBridge a C h
  · rw [Sym2.eq_swap]
    exact incident_isBridge b B h
  · exact False.elim h

end SimpleGraph
