/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` (Formal Conjectures):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

/-
# Classical graph Ramsey numbers
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
The arbitrary-graph Ramsey API is adapted from
`google-deepmind/formal-conjectures@62f56e8e4dab933a720f649721875c478b0ecf1c`,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`.
-/

@[expose] public section

namespace SimpleGraph

/-- **The Ramsey property for cliques.** For natural numbers $s$, $t$ and $N$, the classical
Ramsey property for $(s, t)$ holds at $N$ when every simple graph $G$ on $N$ vertices contains the
complete graph $K_s$ as a subgraph, or its complement $\overline{G}$ contains $K_t$ as a subgraph.

Thus the graph and its complement encode the two colors of a complete graph. -/
def classicalRamsey (s t N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N),
    IsContained (completeGraph (Fin s)) G ∨
      IsContained (completeGraph (Fin t)) Gᶜ

/-- **Classical Ramsey numbers.** For natural numbers $s$ and $t$, the Ramsey number $R(s, t)$ is
the least $N$ such that every simple graph on $N$ vertices contains the complete graph $K_s$ as a
subgraph or has a complement containing $K_t$ as a subgraph, and $0$ if there is no such $N$.

Such an $N$ always exists by the finite Ramsey theorem. -/
noncomputable def graphRamsey (s t : ℕ) : ℕ :=
  sInf {N : ℕ | classicalRamsey s t N}

/-- **Classical Ramsey numbers as an infimum.** For all natural numbers $s$ and $t$, the Ramsey
number $R(s, t)$ equals the infimum in $\mathbb{N}$ (where the empty set has infimum $0$) of the
set of $N$ such that every simple graph on $N$ vertices contains the complete graph $K_s$ as a
subgraph or has a complement containing $K_t$ as a subgraph. -/
theorem graphRamsey_eq_sInf (s t : ℕ) :
    graphRamsey s t = sInf {N : ℕ | classicalRamsey s t N} :=
  rfl

/-- **Ramsey number of a pair of graphs.** For finite simple graphs $G$ and $H$, the Ramsey number
$R(G, H)$ is the least $n$ such that every simple graph $C$ on $n$ vertices contains a copy of $G$
as a subgraph or has a complement containing a copy of $H$ as a subgraph, and $0$ if there is no
such $n$. -/
@[nolint unusedArguments]
noncomputable def graphPairRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ}

/-- **The pair Ramsey number as an infimum.** For finite simple graphs $G$ and $H$, the Ramsey
number $R(G, H)$ equals the infimum in $\mathbb{N}$ (where the empty set has infimum $0$) of the
set of $n$ such that every simple graph $C$ on $n$ vertices contains a copy of $G$ as a subgraph
or has a complement containing a copy of $H$ as a subgraph. -/
theorem graphPairRamsey_eq_sInf {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    graphPairRamsey G H =
      sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), G.IsContained C ∨ H.IsContained Cᶜ} :=
  rfl

/-- Monotonicity of the pair-Ramsey property in the number of vertices: if
every graph on `N` vertices contains `G` or its complement contains `H`,
then so does every graph on `M ≥ N` vertices (restrict to the first `N`
vertices and push the witness copy forward along `Fin.castLE`). -/
theorem pairRamsey_mono {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {N M : ℕ} (hNM : N ≤ M)
    (hR : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ := by
  intro C
  have hC := hR (C.comap (Fin.castLE hNM))
  rcases hC with h1 | h2
  · obtain ⟨f⟩ := h1
    refine Or.inl ⟨⟨⟨fun i => Fin.castLE hNM (f.toHom i), fun {x y} hadj => ?_⟩,
      ?_⟩⟩
    · exact f.toHom.map_adj hadj
    · exact (Fin.castLE_injective hNM).comp f.injective
  · obtain ⟨f⟩ := h2
    refine Or.inr ⟨⟨⟨fun i => Fin.castLE hNM (f.toHom i), fun {x y} hadj => ?_⟩,
      ?_⟩⟩
    · have h2 := f.toHom.map_adj hadj
      rw [compl_adj] at h2 ⊢
      refine ⟨?_, h2.2⟩
      intro heq
      exact h2.1 (Fin.castLE_injective hNM heq)
    · exact (Fin.castLE_injective hNM).comp f.injective

/-- Symmetry of the pair-Ramsey number: complementing the coloring swaps the
two roles. -/
theorem graphPairRamsey_symm {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    graphPairRamsey G H = graphPairRamsey H G := by
  rw [graphPairRamsey_eq_sInf, graphPairRamsey_eq_sInf]
  congr 1
  ext n
  constructor
  · intro h C
    rcases h Cᶜ with h1 | h1
    · exact Or.inr h1
    · rw [compl_compl] at h1
      exact Or.inl h1
  · intro h C
    rcases h Cᶜ with h1 | h1
    · exact Or.inr h1
    · rw [compl_compl] at h1
      exact Or.inl h1

/-- **Diagonal Ramsey number of a graph.** For a finite simple graph $G$, the diagonal Ramsey
number of $G$ is $R(G, G)$: the least $n$ such that for every simple graph $C$ on $n$ vertices,
$C$ or its complement contains a copy of $G$ as a subgraph, and $0$ if there is no such $n$. -/
noncomputable def diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphPairRamsey G G

/-- **Ramsey size linear graphs.** Let $G$ be a finite simple graph. For a finite simple graph
$H$, write $R(G, H)$ for the least $m$ such that every simple graph on $m$ vertices contains a
copy of $G$ or has a complement containing a copy of $H$ ($0$ if there is no such $m$), and write
$e(H)$ for the number of edges of $H$. Then $G$ is Ramsey size linear if there is a real constant
$c > 0$ such that for every $n$ and every simple graph $H$ on $n$ vertices with no isolated
vertices, $R(G, H) \le c \cdot e(H)$. -/
def IsRamseySizeLinear {α : Type*} [Fintype α] (G : SimpleGraph α) : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) →
    (graphPairRamsey G H : ℝ) ≤ c * H.edgeSet.ncard

/-! ### Small Ramsey bounds -/

section SmallBounds

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- **Degree bound in a triangle-free graph.** If a simple graph $G$ on a finite vertex set has no
triangle and its complement $G^c$ has no clique of size $k$, then every vertex $v$ has degree
$\deg_G(v) < k$, because the neighbors of $v$ are pairwise non-adjacent.

Source: derived here. -/
theorem degree_lt_of_cliqueFree_three [Fintype V] [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  by_contra! h
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) h
  apply hI s
  refine ⟨(G.isClique_compl).mpr ((G.isIndepSet_neighborSet_of_triangleFree hG v).mono ?_), hcard⟩
  simpa only [← G.coe_neighborFinset v] using Finset.coe_subset.mpr hs

/-- **Cliques among the non-neighbors of a vertex.** Let $G$ be a simple graph with no triangle
whose complement has no clique of size $k + 1$, and let $H$ be the subgraph of $G$ induced on the
vertices $w \ne v$ not adjacent to a vertex $v$. Then $H$ has no triangle and its complement has no
clique of size $k$.

Source: derived here. -/
theorem induce_nonneighbors_cliqueFree {v : V} (hG : G.CliqueFree 3)
    (hI : Gᶜ.CliqueFree (k + 1)) :
    let H := G.induce (Gᶜ.neighborSet v)
    H.CliqueFree 3 ∧ Hᶜ.CliqueFree k := by
  classical
  let S := Gᶜ.neighborSet v
  have he : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext a b
    simp [compl_adj, Subtype.ext_iff]
  refine ⟨(G.cliqueFree_induce_iff S 3).2 hG.cliqueFreeOn, ?_⟩
  change (G.induce S)ᶜ.CliqueFree k
  rw [he, cliqueFree_induce_iff]
  exact fun _ hs hc => hI _ (hc.insert fun b hb => hs hb)

/-- **The bound $R(3, 3) \le 6$.** Let $G$ be a simple graph on a finite vertex set $V$ such that
neither $G$ nor its complement $G^c$ contains a triangle. Then $|V| < 6$.

Source: derived here. -/
theorem card_lt_six_of_cliqueFree_three_three [Fintype V]
    (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree 3) : Fintype.card V < 6 := by
  classical
  by_contra! h
  have ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hd := degree_lt_of_cliqueFree_three hG hI v
  have hc := degree_lt_of_cliqueFree_three hI
    (by simpa only [compl_compl] using hG) v
  rw [degree_compl] at hc
  omega

/-- **The bound $R(3, 4) \le 9$.** Let $G$ be a simple graph on a finite vertex set $V$ with no
triangle whose complement $G^c$ has no clique of size $4$. Then $|V| < 9$.

Source: derived here. -/
theorem card_lt_nine_of_cliqueFree_three_four [Fintype V]
    (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree 4) : Fintype.card V < 9 := by
  classical
  by_contra! h
  -- Each vertex has at most three neighbors and at most five non-neighbors.
  have bounds (v : V) : G.degree v = 3 ∧ Fintype.card V = 9 := by
    have hd := degree_lt_of_cliqueFree_three hG hI v
    obtain ⟨ht, hi⟩ := induce_nonneighbors_cliqueFree (v := v) hG hI
    have hc := card_lt_six_of_cliqueFree_three_three ht hi
    rw [card_neighborSet_eq_degree, degree_compl] at hc
    omega
  have ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  -- A cubic graph on nine vertices would have odd degree sum.
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [fun w => (bounds w).1, Finset.sum_const, Finset.card_univ, (bounds v).2,
    smul_eq_mul] at hsum
  omega

/-- **Deciding clique-freeness by sublists.** Let $G$ be a simple graph on $\{0, \dots, n - 1\}$
with decidable adjacency. If no sublist of length $k$ of $(0, 1, \dots, n - 1)$ is pairwise adjacent
in $G$, then $G$ has no clique of size $k$.

Source: derived here. -/
theorem cliqueFree_of_sublistsLen {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (h : ((List.finRange n).sublistsLen k).all (fun l => !decide (l.Pairwise G.Adj)) = true) :
    G.CliqueFree k := by
  intro s hs
  let l := (List.finRange n).filter (· ∈ s)
  have hmem (v : Fin n) : v ∈ l ↔ v ∈ s := by simp [l]
  have he : l.toFinset = s := by ext v; simp [hmem]
  have hd : l.Nodup := (List.nodup_finRange n).filter _
  have hl : l ∈ (List.finRange n).sublistsLen k := by
    refine List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩
    rw [← List.toFinset_card_of_nodup hd, he, hs.card_eq]
  have hc : l.Pairwise G.Adj := hd.imp_of_mem fun ha hb =>
    hs.isClique ((hmem _).mp ha) ((hmem _).mp hb)
  simpa [hc] using List.all_eq_true.mp h l hl

end SmallBounds

end SimpleGraph
