/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Maximal bare paths and returning cycles

The endpoints of a bare path can coincide only in the cycle case. The object retained is
the subgraph traced by the walk, not the endpoint pair or the order of traversal.
-/

@[expose] public section

open SimpleGraph

namespace BareSubgraphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A branch vertex of a finite simple graph has at least three neighbors. -/
def branch (x : V) : Prop := 3 ≤ G.degree x

/-- The distinct-end case of a bare path in a finite simple graph: a positive-length path
between two different branch vertices. No vertex repeats, and each internal vertex has degree
two in the ambient graph. -/
def straight {x y : V} (w : G.Walk x y) : Prop :=
  x ≠ y ∧ branch G x ∧ branch G y ∧ 0 < w.length ∧ w.IsPath ∧
    ∀ z ∈ w.support, z ≠ x → z ≠ y → G.degree z = 2

/-- A returning bare cycle in a finite simple graph starts and ends at a branch vertex.
It has at least three edges, repeats only the base vertex at the end, and all other vertices
have degree two in the ambient graph. -/
def returning {x : V} (w : G.Walk x x) : Prop :=
  branch G x ∧ 3 ≤ w.length ∧ w.IsCycle ∧ ∀ z ∈ w.support, z ≠ x → G.degree z = 2

/-- **Maximal bare paths and returning cycles.** In a finite simple graph $G$, a branch vertex
has degree at least three. A maximal bare path is the subgraph traced by a positive-length
simple path between distinct branch vertices or by a simple cycle of at least three edges
returning to its only branch vertex. In either case all vertices other than the ends have
degree two in $G$. A return has its base vertex as both ends. The subgraph identifies the
path, so traversal direction does not matter and different paths can share their ends.

Source: [M. Missethan, *Global and local properties of random planar graphs* (doctoral thesis,
Graz University of Technology, February 2022, §1.4.1, pp. 15–16 and §2.2.3, p. 35,
for the degrees, ends, returns and parallel edges of the kernel)][missethan2022planar]
(not read; unverified). -/
def maximal (S : G.Subgraph) : Prop :=
  (∃ x y, ∃ w : G.Walk x y, straight G w ∧ w.toSubgraph = S) ∨
  (∃ x, ∃ w : G.Walk x x, returning G w ∧ w.toSubgraph = S)

/-- In a finite simple graph, the branch vertices are exactly the vertices of degree at
least three. Reversal preserves both kinds of bare walk and their maximal bare subgraphs.
Length counts edges. Vertices do not repeat along a path between distinct ends, or after
dropping the initial vertex of a return. The base is the only branch on a return. Two bare
paths between the same distinct endpoints that trace different subgraphs give distinct
maximal bare paths.

Source: [The Mathlib Community, *Mathlib* (SimpleGraph.Walk.IsPath.reverse,
SimpleGraph.Walk.IsCycle.reverse, SimpleGraph.Walk.IsPath.support_nodup,
SimpleGraph.Walk.IsCycle.support_nodup, SimpleGraph.Walk.length_edges and
SimpleGraph.Walk.toSubgraph_reverse)][mathlib-v4-36-0]. -/
theorem rules :
    (∀ x, branch G x ↔ 3 ≤ G.degree x) ∧
    (∀ x y, ∀ w : G.Walk x y, straight G w → straight G w.reverse ∧
      w.support.Nodup ∧ w.length = w.edges.length ∧ w.reverse.toSubgraph = w.toSubgraph ∧
      maximal G w.toSubgraph) ∧
    (∀ x, ∀ w : G.Walk x x, returning G w → returning G w.reverse ∧
      w.support.tail.Nodup ∧ w.length = w.edges.length ∧ w.reverse.toSubgraph = w.toSubgraph ∧
      (∀ y ∈ w.support, branch G y ↔ y = x) ∧ maximal G w.toSubgraph) ∧
    (∀ x y, ∀ a b : G.Walk x y, straight G a → straight G b → a.toSubgraph ≠ b.toSubgraph →
      maximal G a.toSubgraph ∧ maximal G b.toSubgraph ∧ a.toSubgraph ≠ b.toSubgraph) := by
  have path {x y} (w : G.Walk x y) (hw : straight G w) : maximal G w.toSubgraph :=
    Or.inl ⟨x, y, w, hw, rfl⟩
  refine ⟨fun _ ↦ Iff.rfl, ?_, ?_, fun _ _ a b ha hb h ↦ ⟨path a ha, path b hb, h⟩⟩
  · intro x y w hw
    have hm := path w hw
    obtain ⟨hne, hx, hy, hl, hp, hd⟩ := hw
    refine ⟨⟨hne.symm, hy, hx, by simpa using hl, hp.reverse, ?_⟩, hp.support_nodup,
      w.length_edges.symm, w.toSubgraph_reverse, hm⟩
    exact fun z hz zy zx ↦ hd z (by simpa using hz) zx zy
  · intro x w hw
    have hm : maximal G w.toSubgraph := Or.inr ⟨x, w, hw, rfl⟩
    obtain ⟨hx, hl, hc, hd⟩ := hw
    refine ⟨⟨hx, by simpa using hl, hc.reverse, ?_⟩, hc.support_nodup,
      w.length_edges.symm, w.toSubgraph_reverse, ?_, hm⟩
    · exact fun z hz zx ↦ hd z (by simpa using hz) zx
    · intro y hy
      refine ⟨fun hb ↦ ?_, fun he ↦ he.symm ▸ hx⟩
      by_contra hne
      simp [branch, hd y hy hne] at hb

end BareSubgraphs
