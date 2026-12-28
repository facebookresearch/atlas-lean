/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability
import Mathlib.Tactic.FinCases

/-! Tests for embedded spanning trees and the recombination–mutation model: a tree-child network
with one reticulation joined to the root, which has two arc choices and an embedded spanning
tree that is not an $X$-tree, and the two rooted trees $((a, b), c)$ and $((a, c), b)$, which
satisfy the hypotheses that the identifiability statements place on the networks, get equal
alignment weights with a one-letter alphabet, and have different embedded spanning trees. -/

namespace DomainsTest.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability

/-! ### Degrees and reticulations of small directed graphs -/

section Degrees

variable {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]

private theorem inDegree_eq_card_filter (v : Fin n) :
    inDegree G v = ((Finset.univ : Finset (Fin n)).filter (G.Adj · v)).card :=
  Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)

private theorem outDegree_eq_card_filter (v : Fin n) :
    Digraph.SecondNeighborhood.outDegree G v =
      ((Finset.univ : Finset (Fin n)).filter (G.Adj v ·)).card := by
  simp only [Digraph.SecondNeighborhood.outDegree, Digraph.SecondNeighborhood.outNeighborhood,
    ← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- With no reticulation, the tree of the unique arc choice has the arcs of the graph. -/
private theorem spanningTree_adj_of_forall_not {G : Digraph (Fin n)}
    (hG : ∀ v, ¬ IsReticulation G v) (c : ArcChoice G) (u w : Fin n) :
    (spanningTree G c).Adj u w ↔ G.Adj u w :=
  ⟨fun h => h.1, fun h => ⟨h, fun hr => absurd hr (hG w)⟩⟩

private theorem reticulationCount_eq_zero_of_forall_not {G : Digraph (Fin n)}
    (hG : ∀ v, ¬ IsReticulation G v) : reticulationCount G = 0 := by
  rw [reticulationCount, Nat.card_eq_zero]
  exact Or.inl ⟨fun v => hG v.1 v.2⟩

private theorem isTreeChild_of_forall_not {G : Digraph (Fin n)} {ρ : Fin n}
    (h : IsNetwork G ρ) (hG : ∀ v, ¬ IsReticulation G v) : IsTreeChild G ρ := by
  refine ⟨h, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ : ({w | G.Adj v w} : Set (Fin n)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero hv
  exact ⟨w, hw, hG w⟩

/-- With a one-letter alphabet and no reticulation, every alignment has weight $1$. -/
private theorem alignmentLaw_unit {G : Digraph (Fin n)} (hG : ∀ v, ¬ IsReticulation G v)
    {X : Type*} (ι : X → Fin n) (μ p : ℝ) (L : ℕ) (A : Fin L → X → Unit) :
    alignmentLaw G ι μ p L A = 1 := by
  have : IsEmpty {v : Fin n // IsReticulation G v} := ⟨fun v => hG v.1 v.2⟩
  have : Unique (ArcChoice G) := Pi.uniqueOfIsEmpty _
  rw [alignmentLaw, Fintype.sum_unique, reticulationCount_eq_zero_of_forall_not hG]
  simp [switchWeight, treeCharacterLaw, substitutionWeight]

end Degrees

/-! ### A tree-child network with an arc from the root to a reticulation

The network with root `0`, tree vertex `1`, reticulation `2` and leaves `3` and `4` labelled by
the taxa `0` and `1`, and arcs `0 → 1`, `0 → 2`, `1 → 2`, `1 → 3`, `2 → 4`. -/

/-- The arcs of the network with a reticulation below the root. -/
def rootReticulationArcs : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]

/-- The network with a reticulation below the root. -/
def rootReticulation : Digraph (Fin 5) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ rootReticulationArcs

instance : DecidableRel rootReticulation.Adj := fun u v =>
  decidable_of_iff (((u : ℕ), (v : ℕ)) ∈ rootReticulationArcs) Iff.rfl

/-- The taxa of the network with a reticulation below the root. -/
def rootReticulationTaxa : Fin 2 → Fin 5 := fun i => ⟨i.val + 3, by omega⟩

private theorem isNetworkOn_rootReticulation :
    IsNetworkOn rootReticulation 0 rootReticulationTaxa := by
  have htop : rootReticulation.IsTopologicalOrder (finCongr (Fintype.card_fin 5).symm) := by
    intro u v h
    revert u v h
    decide
  refine ⟨⟨htop.isAcyclic, fun v => ?_, ?_, ?_, ?_⟩, by decide, fun v => ?_⟩
  · have h01 : rootReticulation.Adj 0 1 := by decide
    have h02 : rootReticulation.Adj 0 2 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .single h02
    · exact .tail (.single h01) (by decide)
    · exact .tail (.single h02) (by decide)
  · rw [inDegree_eq_card_filter]
    decide
  · rw [outDegree_eq_card_filter]
    decide
  · intro v _
    simp only [inDegree_eq_card_filter, outDegree_eq_card_filter]
    revert v
    decide
  · rw [outDegree_eq_card_filter, Set.mem_range]
    revert v
    decide

/-- The network with a reticulation below the root is tree-child, has one reticulation, two arc
choices and two embedded spanning trees, and one of its embedded spanning trees is not an
$X$-tree. -/
example : IsTreeChild rootReticulation 0 ∧ reticulationCount rootReticulation = 1 ∧
    Nat.card (ArcChoice rootReticulation) = 2 ∧
    embeddedSpanningTreeCount rootReticulation rootReticulationTaxa = 2 ∧
    ∃ c : ArcChoice rootReticulation,
      ¬ IsXTree (spanningTree rootReticulation c).toSimpleGraphInclusive rootReticulationTaxa := by
  have hset : {v : Fin 5 | IsReticulation rootReticulation v} = {2} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsReticulation, inDegree_eq_card_filter]
    revert v
    decide
  have hret : reticulationCount rootReticulation = 1 := by
    rw [reticulationCount]
    change Nat.card ↥{v : Fin 5 | IsReticulation rootReticulation v} = 1
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  have h2 : IsReticulation rootReticulation 2 := by
    simp only [IsReticulation, inDegree_eq_card_filter]
    decide
  have htc : IsTreeChild rootReticulation 0 := by
    refine ⟨isNetworkOn_rootReticulation.1, fun v hv => ?_⟩
    rw [outDegree_eq_card_filter] at hv
    simp only [IsReticulation, inDegree_eq_card_filter]
    revert v
    decide
  refine ⟨htc, hret, ?_, ?_,
    exists_not_isXTree_of_adj_root isNetworkOn_rootReticulation (by decide) h2⟩
  · rw [card_arcChoice, hret]
    rfl
  · rw [embeddedSpanningTreeCount_eq_of_isTreeChild isNetworkOn_rootReticulation htc, hret]
    rfl

/-! ### The rooted trees $((a, b), c)$ and $((a, c), b)$

Both have root `0`, inner vertex `1` and leaves `2`, `3` and `4` labelled by the taxa $a = 0$,
$b = 1$ and $c = 2$. -/

/-- The arcs of the rooted tree $((a, b), c)$. -/
def cherryABArcs : List (ℕ × ℕ) := [(0, 1), (0, 4), (1, 2), (1, 3)]

/-- The arcs of the rooted tree $((a, c), b)$. -/
def cherryACArcs : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 2), (1, 4)]

/-- The rooted tree $((a, b), c)$. -/
def cherryAB : Digraph (Fin 5) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ cherryABArcs

/-- The rooted tree $((a, c), b)$. -/
def cherryAC : Digraph (Fin 5) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ cherryACArcs

instance : DecidableRel cherryAB.Adj := fun u v =>
  decidable_of_iff (((u : ℕ), (v : ℕ)) ∈ cherryABArcs) Iff.rfl

instance : DecidableRel cherryAC.Adj := fun u v =>
  decidable_of_iff (((u : ℕ), (v : ℕ)) ∈ cherryACArcs) Iff.rfl

/-- The taxa $a$, $b$, $c$ of both trees. -/
def threeTaxa : Fin 3 → Fin 5 := fun i => ⟨i.val + 2, by omega⟩

private theorem isNetworkOn_cherryAB : IsNetworkOn cherryAB 0 threeTaxa := by
  have htop : cherryAB.IsTopologicalOrder (finCongr (Fintype.card_fin 5).symm) := by
    intro u v h
    revert u v h
    decide
  refine ⟨⟨htop.isAcyclic, fun v => ?_, ?_, ?_, ?_⟩, by decide, fun v => ?_⟩
  · have h01 : cherryAB.Adj 0 1 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .tail (.single h01) (by decide)
    · exact .tail (.single h01) (by decide)
    · exact .single (by decide)
  · rw [inDegree_eq_card_filter]
    decide
  · rw [outDegree_eq_card_filter]
    decide
  · intro v _
    simp only [inDegree_eq_card_filter, outDegree_eq_card_filter]
    revert v
    decide
  · rw [outDegree_eq_card_filter, Set.mem_range]
    revert v
    decide

private theorem isNetworkOn_cherryAC : IsNetworkOn cherryAC 0 threeTaxa := by
  have htop : cherryAC.IsTopologicalOrder (finCongr (Fintype.card_fin 5).symm) := by
    intro u v h
    revert u v h
    decide
  refine ⟨⟨htop.isAcyclic, fun v => ?_, ?_, ?_, ?_⟩, by decide, fun v => ?_⟩
  · have h01 : cherryAC.Adj 0 1 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .tail (.single h01) (by decide)
    · exact .single (by decide)
    · exact .tail (.single h01) (by decide)
  · rw [inDegree_eq_card_filter]
    decide
  · rw [outDegree_eq_card_filter]
    decide
  · intro v _
    simp only [inDegree_eq_card_filter, outDegree_eq_card_filter]
    revert v
    decide
  · rw [outDegree_eq_card_filter, Set.mem_range]
    revert v
    decide

private theorem not_isReticulation_cherryAB (v : Fin 5) : ¬ IsReticulation cherryAB v := by
  simp only [IsReticulation, inDegree_eq_card_filter]
  revert v
  decide

private theorem not_isReticulation_cherryAC (v : Fin 5) : ¬ IsReticulation cherryAC v := by
  simp only [IsReticulation, inDegree_eq_card_filter]
  revert v
  decide

/-- Each tree satisfies the hypotheses on its network in the identifiability statements, with
$\omega = 0$: it is a binary phylogenetic network on the taxa, it is tree-child, it has no
reticulation, its embedded spanning trees are $X$-trees, and it has $2^0$ of them. -/
example : IsNetworkOn cherryAB 0 threeTaxa ∧ IsTreeChild cherryAB 0 ∧
    reticulationCount cherryAB = 0 ∧
    (∀ c, IsXTree (spanningTree cherryAB c).toSimpleGraphInclusive threeTaxa) ∧
    embeddedSpanningTreeCount cherryAB threeTaxa = 2 ^ 0 ∧
    IsNetworkOn cherryAC 0 threeTaxa ∧ IsTreeChild cherryAC 0 ∧
    reticulationCount cherryAC = 0 ∧
    (∀ c, IsXTree (spanningTree cherryAC c).toSimpleGraphInclusive threeTaxa) ∧
    embeddedSpanningTreeCount cherryAC threeTaxa = 2 ^ 0 := by
  have hAB := isTreeChild_of_forall_not isNetworkOn_cherryAB.1 not_isReticulation_cherryAB
  have hAC := isTreeChild_of_forall_not isNetworkOn_cherryAC.1 not_isReticulation_cherryAC
  have rAB := reticulationCount_eq_zero_of_forall_not not_isReticulation_cherryAB
  have rAC := reticulationCount_eq_zero_of_forall_not not_isReticulation_cherryAC
  refine ⟨isNetworkOn_cherryAB, hAB, rAB, (forall_isXTree_iff isNetworkOn_cherryAB hAB).mpr
      fun v _ => not_isReticulation_cherryAB v, ?_, isNetworkOn_cherryAC, hAC, rAC,
    (forall_isXTree_iff isNetworkOn_cherryAC hAC).mpr fun v _ => not_isReticulation_cherryAC v, ?_⟩
  · rw [embeddedSpanningTreeCount_eq_of_isTreeChild isNetworkOn_cherryAB hAB, rAB]
  · rw [embeddedSpanningTreeCount_eq_of_isTreeChild isNetworkOn_cherryAC hAC, rAC]

/-- With the one-letter alphabet `Unit`, the two trees give every alignment of every length the
same weight, for all values of $\mu$ and $p$. -/
example (μ p : ℝ) (L : ℕ) (A : Fin L → Fin 3 → Unit) :
    alignmentLaw cherryAB threeTaxa μ p L A = alignmentLaw cherryAC threeTaxa μ p L A := by
  rw [alignmentLaw_unit not_isReticulation_cherryAB, alignmentLaw_unit not_isReticulation_cherryAC]

/-- The embedded spanning tree of $((a, b), c)$ is not an embedded spanning tree of
$((a, c), b)$. -/
example (c : ArcChoice cherryAB) :
    ¬ IsEmbeddedSpanningTree cherryAC threeTaxa
      (spanningTree cherryAB c).toSimpleGraphInclusive threeTaxa := by
  -- `a` and `b` have a common neighbour in the first tree and none in the second
  rintro ⟨c', e, he⟩
  have ha : e 2 = 2 := he 0
  have hb : e 3 = 3 := he 1
  have hAB : ∀ u w, (spanningTree cherryAB c).toSimpleGraphInclusive.Adj u w ↔
      u ≠ w ∧ (cherryAB.Adj u w ∨ cherryAB.Adj w u) := fun u w => by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      spanningTree_adj_of_forall_not not_isReticulation_cherryAB]
  have hAC : ∀ u w, (spanningTree cherryAC c').toSimpleGraphInclusive.Adj u w ↔
      u ≠ w ∧ (cherryAC.Adj u w ∨ cherryAC.Adj w u) := fun u w => by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      spanningTree_adj_of_forall_not not_isReticulation_cherryAC]
  have hm2 : (spanningTree cherryAC c').toSimpleGraphInclusive.Adj (e.symm 1) 2 := by
    rw [← e.map_adj_iff, e.apply_symm_apply, ha, hAB]
    decide
  have hm3 : (spanningTree cherryAC c').toSimpleGraphInclusive.Adj (e.symm 1) 3 := by
    rw [← e.map_adj_iff, e.apply_symm_apply, hb, hAB]
    decide
  rw [hAC] at hm2 hm3
  have key : ∀ m : Fin 5, m ≠ 2 ∧ (cherryAC.Adj m 2 ∨ cherryAC.Adj 2 m) →
      m ≠ 3 ∧ (cherryAC.Adj m 3 ∨ cherryAC.Adj 3 m) → False := by
    decide
  exact key _ hm2 hm3

end DomainsTest.Biology.Phylogenetics.TreeChildEmbeddedTreesIdentifiability
