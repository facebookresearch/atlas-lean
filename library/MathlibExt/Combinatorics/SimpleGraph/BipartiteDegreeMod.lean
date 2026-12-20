/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Degrees modulo `q` in finite bipartite graphs

In a finite bipartite simple graph, the degrees of the vertices on the two sides of a bipartition
have equal sums (`SimpleGraph.isBipartiteWith_sum_degrees_eq`). So, for every natural number `q`,
a vertex whose degree is not a multiple of `q` is never the only one.

## Main results

* `SimpleGraph.IsBipartite.exists_ne_not_dvd_degree`: in a finite bipartite simple graph, if a
  vertex `v` has a degree that is not a multiple of `q`, then so does some vertex `w ≠ v`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]

/-- **A finite bipartite graph with a vertex of degree not a multiple of q has another.** Let $G$ be
a finite bipartite simple graph, that is, one whose vertices can be coloured with two colours so
that adjacent vertices get different colours, and let $q \in \mathbb{N}$. If a vertex $v$ of $G$ has
a degree that is not a multiple of $q$, then some vertex $w \ne v$ has a degree that is not a
multiple of $q$.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1, p. 1,
  which gives this principle as the one behind $\mathsf{PPA}_q$;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: §3.1, p. 5, which states it for every $k \ge 2$ and argues from the degree
  sums of the two sides. The statement for every $q \in \mathbb{N}$, $q = 0$ and $q = 1$ included,
  is derived here, from the equality of the degree sums over the two colour classes of $G$. -/
theorem IsBipartite.exists_ne_not_dvd_degree (hG : G.IsBipartite) {q : ℕ} {v : V}
    (hv : ¬q ∣ G.degree v) : ∃ w, w ≠ v ∧ ¬q ∣ G.degree w := by
  classical
  have := Fintype.ofFinite V
  by_contra! h
  obtain ⟨c, hc⟩ := hG
  -- The two colour classes of a `2`-colouring `c` of `G` are a bipartition of `G`.
  have hbip : G.IsBipartiteWith ↑(Finset.univ.filter fun x => c x = 0)
      ↑(Finset.univ.filter fun x => c x = 1) := by
    refine ⟨?_, fun x y hxy => ?_⟩
    · rw [Finset.disjoint_coe, Finset.disjoint_filter]
      intro x _ hx
      simp [hx]
    · have hne := hc hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      revert hne
      generalize c x = a
      generalize c y = b
      revert a b
      decide
  -- A degree sum over vertices other than `v` is a multiple of `q`.
  have hdvd (s : Finset V) (hs : v ∉ s) : q ∣ ∑ x ∈ s, G.degree x :=
    Finset.dvd_sum fun x hx => h x (ne_of_mem_of_not_mem hx hs)
  -- So no degree sum over a set containing `v` equals one over a set without `v`.
  have key (s t : Finset V) (hs : v ∈ s) (ht : v ∉ t)
      (hst : ∑ x ∈ s, G.degree x = ∑ x ∈ t, G.degree x) : False := by
    have hsum := hdvd t ht
    rw [← hst, ← Finset.add_sum_erase s _ hs] at hsum
    exact hv ((Nat.dvd_add_left (hdvd _ (Finset.notMem_erase v s))).1 hsum)
  have hsum := isBipartiteWith_sum_degrees_eq hbip
  rcases Fin.exists_fin_two.mp ⟨c v, rfl⟩ with h0 | h1
  · exact key _ _ (by simp [h0]) (by simp [h0]) hsum
  · exact key _ _ (by simp [h1]) (by simp [h1]) hsum.symm

end SimpleGraph
