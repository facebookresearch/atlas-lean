/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Ramsey numbers of trees against complete graphs

A tree can be embedded greedily when the minimum degree is large. Otherwise a low-degree
vertex extends an independent set from outside its closed neighbourhood.
-/

public section

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **Embedding a tree under a minimum-degree bound.** A finite nonempty simple graph $G$
contains a copy of the finite tree $T$ if $\delta(G)\ge |V(T)|-1$.

Source: G. Besomi, M. Pavez-Signé and M. Stein, *Maximum and minimum degree conditions for
embedding trees*,
[§1, p. 2, paragraph “Minimum degree”](https://arxiv.org/pdf/1808.09934#page=2).
The bound there is the number of edges of the tree; a tree on $n$ vertices has $n-1$ edges.
The one-vertex case is not stated separately in the source and is proved here. -/
theorem IsTree.isContained_of_minDegree {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) (G : SimpleGraph W)
    [Nonempty W] [DecidableRel G.Adj] (hdeg : Fintype.card V - 1 ≤ G.minDegree) : T ⊑ G := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h =>
    obtain ⟨w⟩ := ‹Nonempty W›
    exact ⟨⟨⟨fun _ ↦ w, fun {i j} hij ↦ (hij.ne (h.elim i j)).elim⟩, fun i j _ ↦ h.elim i j⟩⟩
  | inr h =>
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, huv, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let S : Set V := {v}ᶜ
    let u' : S := ⟨u, huv.ne.symm⟩
    have htree : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce S⟩
    have hcard : Fintype.card S = Fintype.card V - 1 := by
      dsimp only [S]
      rw [Fintype.card_compl_set, Set.card_singleton]
    have hlt : Fintype.card S < Fintype.card V := by have := Fintype.one_lt_card (α := V); omega
    obtain ⟨f⟩ := htree.isContained_of_minDegree G (by omega)
    let used := Finset.univ.image f
    have hu : f u' ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hused : used.card = Fintype.card S := by
      exact (Finset.card_image_of_injective Finset.univ (show Function.Injective (⇑f) from
        f.injective)).trans Finset.card_univ
    -- The vertex f(u) itself occupies no place in its own neighbourhood.
    have hsmall : (used.erase (f u')).card < (G.neighborFinset (f u')).card := by
      rw [card_neighborFinset_eq_degree]
      have := Finset.card_erase_add_one hu
      have := G.minDegree_le_degree (f u')
      omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    have haz := (G.mem_neighborFinset _ _).mp hz
    have hnew (s : S) : z ≠ f s := fun he ↦ hz' (Finset.mem_erase.mpr
      ⟨haz.ne.symm, he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
    let g (x : V) := if hx : x = v then z else f ⟨x, hx⟩
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro i j hij
      obtain rfl | hi := eq_or_ne i v
      · obtain rfl := huniq j hij
        simpa [g, huv.ne.symm, u'] using haz.symm
      obtain rfl | hj := eq_or_ne j v
      · obtain rfl := huniq i hij.symm
        simpa [g, huv.ne.symm, u'] using haz
      simpa [g, hi, hj] using
        (show G.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) from f.toHom.map_adj hij)
    · intro i j he
      by_cases hi : i = v <;> by_cases hj : j = v
      · exact hi.trans hj.symm
      · exact (hnew ⟨j, hj⟩ (by simpa [g, hi, hj] using he)).elim
      · exact (hnew ⟨i, hi⟩ (by simpa [g, hi, hj] using he.symm)).elim
      · exact congrArg Subtype.val (f.injective (show f ⟨i, hi⟩ = f ⟨j, hj⟩ by
          simpa [g, hi, hj] using he))
termination_by Fintype.card V
decreasing_by exact hlt

-- Either the tree embeds immediately, or removing a small closed neighbourhood lets us
-- grow an independent set by one vertex.
private theorem tree_or_independent {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ)
    {W : Type*} [Fintype W] (G : SimpleGraph W) (hn : k * (Fintype.card V - 1) < Fintype.card W) :
    T ⊑ G ∨ completeGraph (Fin (k + 1)) ⊑ Gᶜ := by
  classical
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  cases k with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    obtain ⟨w⟩ := ‹Nonempty W›
    exact .inr ⟨⟨⟨fun _ ↦ w, fun {i j} hij ↦ (hij.ne (Subsingleton.elim i j)).elim⟩,
      fun i j _ ↦ Subsingleton.elim i j⟩⟩
  | succ k =>
    by_cases hdeg : Fintype.card V - 1 ≤ G.minDegree
    · exact .inl (hT.isContained_of_minDegree G hdeg)
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    let N := insert v (G.neighborFinset v)
    let S := (↑N : Set W)ᶜ
    have hN : N.card ≤ Fintype.card V - 1 := by
      exact (Finset.card_insert_le v (G.neighborFinset v)).trans (by
        rw [card_neighborFinset_eq_degree]; omega)
    have hS : k * (Fintype.card V - 1) < Fintype.card S := by
      dsimp only [S]
      rw [Fintype.card_compl_set, ← Set.toFinset_card (N : Set W), Finset.toFinset_coe]
      rw [Nat.succ_mul] at hn
      omega
    rcases tree_or_independent hT k (G.induce S) hS with h | h
    · exact .inl (h.trans ⟨Copy.induce G S⟩)
    · right
      obtain ⟨f⟩ := h
      let g := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
      have hnon (x : S) : ¬ G.Adj v x := fun he ↦ x.property
        (Finset.mem_insert_of_mem (G.mem_neighborFinset v x |>.mpr he))
      have hout : v ∉ Set.range g := by
        rintro ⟨i, hi⟩
        apply (f i).property
        change g i ∈ N
        rw [hi]
        exact Finset.mem_insert_self ..
      let e := Fin.Embedding.cons g hout
      refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
      intro i j hij
      apply (G.compl_adj _ _).mpr
      refine ⟨e.injective.ne hij.ne, ?_⟩
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact (hij.ne rfl).elim
      · exact hnon _
      · exact fun h ↦ hnon _ h.symm
      · rename_i i j
        exact ((G.induce S).compl_adj _ _).mp (f.toHom.map_adj
          (show (completeGraph (Fin (k + 1))).Adj i j from
            fun he ↦ hij.ne (congrArg Fin.succ he))) |>.2
termination_by k

-- On the vertices just below the threshold, take disjoint complete graphs. A connected
-- red copy must stay in one part, and the blue graph is colourable by the part index.
private theorem disjoint_cliques_avoid {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ) :
    ∃ C : SimpleGraph (Fin (k * (Fintype.card V - 1))), ¬ T ⊑ C ∧
      ¬ completeGraph (Fin (k + 1)) ⊑ Cᶜ := by
  classical
  let J := completeEquipartiteGraph k (Fintype.card V - 1)
  let e : Fin (k * (Fintype.card V - 1)) ≃ Fin k × Fin (Fintype.card V - 1) := finProdFinEquiv.symm
  let C := Jᶜ.comap e
  let iso : C ≃g Jᶜ := Iso.comap e Jᶜ
  refine ⟨C, ?_, ?_⟩
  · intro h
    obtain ⟨f⟩ := h.trans ⟨iso.toCopy⟩
    have hpart (x y : V) : (f x).1 = (f y).1 := by
      obtain ⟨p⟩ := hT.connected x y
      induction p with
      | nil => rfl
      | cons hxy _ ih =>
        exact (not_ne_iff.mp (fun hne ↦ ((J.compl_adj _ _).mp (f.toHom.map_adj hxy)).2
          (completeEquipartiteGraph_adj.mpr hne))).trans ih
    have hinj : Function.Injective (fun x ↦ (f x).2) := fun x y hxy ↦
      f.injective (Prod.ext (hpart x y) hxy)
    have hsize := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hsize
    have : Nonempty V := hT.connected.nonempty
    have := Fintype.card_pos (α := V)
    omega
  · intro h
    have hblue := h.trans (Embedding.complEquiv iso.toEmbedding).isContained
    rw [compl_compl] at hblue
    exact hblue.not_cliqueFree (completeEquipartiteGraph_colorable.cliqueFree k.lt_succ_self)

/-- **Ramsey number of a tree against a complete graph.** For a finite tree $T$ on $n$ vertices
and a positive integer $m$, the two-colour Ramsey number $R(T,K_m)$ equals $(m-1)(n-1)+1$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 9.2.1, p. 308
([Chapter 9](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch9.pdf)). -/
theorem IsTree.graphPairRamsey_completeGraph {T : SimpleGraph V} (hT : T.IsTree)
    (m : ℕ) (hm : 0 < m) :
    graphPairRamsey T (completeGraph (Fin m)) = (m - 1) * (Fintype.card V - 1) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one]
  let N := k * (Fintype.card V - 1)
  let P (n : ℕ) := ∀ C : SimpleGraph (Fin n), T ⊑ C ∨ completeGraph (Fin (k + 1)) ⊑ Cᶜ
  have hu : P (N + 1) := fun C ↦ tree_or_independent hT k C (by simp [N])
  change sInf {n | P n} = N + 1
  apply le_antisymm (Nat.sInf_le hu)
  apply le_csInf ⟨_, hu⟩
  intro n hn
  by_contra! hlt
  obtain ⟨C, hred, hblue⟩ := disjoint_cliques_avoid hT k
  exact (pairRamsey_mono (Nat.le_of_lt_succ hlt) hn C).elim hred hblue

end SimpleGraph
