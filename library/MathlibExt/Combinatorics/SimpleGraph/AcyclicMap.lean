/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclicity under injective relabelling

An injective map of vertex types sends an acyclic simple graph to an acyclic image graph.
Mathlib's `SimpleGraph.IsAcyclic.of_map` is the converse.
-/

namespace SimpleGraph

/-- **Acyclicity is preserved by injective relabelling.** Let $G$ be an acyclic simple graph on
$V$ and let $f : V \hookrightarrow V'$ be injective. Then the image graph $f(G)$ on $V'$, whose
edges are the pairs $\{f(a), f(b)\}$ for the edges $\{a, b\}$ of $G$, is acyclic.

Mathlib's `SimpleGraph.IsAcyclic.of_map` proves the converse.

Source: derived here. -/
public theorem IsAcyclic.map {V V' : Type*} {G : SimpleGraph V} (hac : G.IsAcyclic) (f : V ↪ V') :
    (SimpleGraph.map f G).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge] at hac ⊢
  intro x y hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj f G x y).mp hxy
  refine isBridge_iff.mpr fun h => ?_
  apply isBridge_iff.mp (hac hab)
  have : Nonempty V := ⟨a⟩
  obtain ⟨g, hg⟩ := f.injective.hasLeftInverse
  -- Pull a detour around the image edge back to a detour around the original edge.
  let φ : (G.map f).deleteEdges {s(f a, f b)} →g G.deleteEdges {s(a, b)} :=
    ⟨g, by
      intro u v huv
      obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp huv
      obtain ⟨p, q, hpq, rfl, rfl⟩ := (map_adj f G u v).mp hadj
      rw [hg p, hg q, deleteEdges_adj]
      exact ⟨hpq, fun he => hne (congrArg (Sym2.map f) he)⟩⟩
  have hφ : ∀ v, φ (f v) = v := hg
  simpa only [hφ] using h.map φ

end SimpleGraph
