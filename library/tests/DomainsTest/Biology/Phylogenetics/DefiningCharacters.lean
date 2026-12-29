/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.DefiningCharacters
import CSLibExt.Complexity.NPComplete.TBRDistanceDefs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tests for phylogenetic trees defined by characters

* For a binary phylogenetic tree, the coercion keeps the graph and the leaf labels, and the
  vertices on the paths between the leaves of a set of taxa (`spanningVertices`) are those of TBR
  distance's `spanVerts`.
* On every phylogenetic tree, the only vertex on a path between the leaf of one taxon and itself
  is that leaf, and both the partition of the taxa into singletons and a partition with at most
  one part are convex.
* `fourStar`: the star with four leaves is a phylogenetic tree that is not binary (non-vacuity of
  `PhylogeneticTree` beyond the binary case). It is a caterpillar, it has no internal 3-star, the
  character with parts `{0, 1}` and `{2, 3}` is not convex on it, and the empty set of characters
  does not define it. `quartetTree` is a binary phylogenetic tree on the same four taxa.
* Regression: the star with four leaves has no internal subtree isomorphic to the graph on two
  vertices with no edge.
* `snowflakeTree`: the snowflake with its six leaves labelled is a phylogenetic tree with an
  internal 3-star, and it is not a caterpillar.
* For a tree $H$, for instance the snowflake or the 3-star, a phylogenetic tree has an internal
  subtree isomorphic to $H$ exactly when some copy of $H$ in it has internal edges only.
* `edgeTree`: the single edge, with its two vertices labelled, is a binary phylogenetic tree on
  the taxa `0` and `1`; every binary phylogenetic tree on the taxa `0` and `1` is defined by a set
  of at most three characters.
-/

namespace Domains.Biology.Phylogenetics.DefiningCharacters.Tests

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.DefiningCharacters PhylogeneticTree

/-! ### Binary phylogenetic trees -/

/-- The coercion of a binary phylogenetic tree keeps its graph and its leaf labels. -/
example {X : Type} (T : UnrootedBinaryTree X) :
    (T : PhylogeneticTree X).G = T.G ∧ ∀ x, ((T : PhylogeneticTree X).label x).1 = (T.label x).1 :=
  ⟨rfl, fun _ => rfl⟩

/-- On a binary phylogenetic tree, `spanningVertices` is TBR distance's `spanVerts`. -/
example {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X) (A : Finset X) :
    (T : PhylogeneticTree X).spanningVertices A =
      MetaMathlibExt.Complexity.NPComplete.TBRDistance.spanVerts T A :=
  rfl

/-! ### Every phylogenetic tree -/

/-- The only vertex on a path between the leaf of a taxon and itself is that leaf. -/
theorem spanningVertices_singleton {X : Type} (T : PhylogeneticTree X) (x : X) :
    T.spanningVertices {x} = {(T.label x : T.V)} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨x, Finset.mem_singleton_self x, x, Finset.mem_singleton_self x, .nil, .nil,
      List.mem_singleton_self _⟩, ?_⟩
  rintro v ⟨a, ha, b, hb, p, hp, hv⟩
  obtain rfl := Finset.mem_singleton.1 ha
  obtain rfl := Finset.mem_singleton.1 hb
  rw [SimpleGraph.Walk.nil_iff_support_eq.1 (SimpleGraph.Walk.isPath_iff_nil.1 hp)] at hv
  exact List.mem_singleton.1 hv

/-- The partition of the taxa into singletons is convex on every phylogenetic tree. -/
theorem isConvex_bot {X : Type} [Fintype X] [DecidableEq X] (T : PhylogeneticTree X) :
    T.IsConvex ⊥ := by
  intro A hA B hB hAB
  rw [Finpartition.parts_bot, Finset.mem_map] at hA hB
  obtain ⟨x, -, rfl⟩ := hA
  obtain ⟨y, -, rfl⟩ := hB
  simp only [Function.Embedding.coeFn_mk, ne_eq, Finset.singleton_inj] at hAB ⊢
  rw [spanningVertices_singleton, spanningVertices_singleton, Set.disjoint_singleton]
  exact fun h => hAB (T.label.injective (Subtype.ext h))

/-- A partition of the taxa with at most one part is convex on every phylogenetic tree. -/
theorem isConvex_top {X : Type} [Fintype X] [DecidableEq X] (T : PhylogeneticTree X) :
    T.IsConvex ⊤ := by
  classical
  intro A hA B hB hAB
  have hA' := Finpartition.parts_top_subset (Finset.univ : Finset X) hA
  have hB' := Finpartition.parts_top_subset (Finset.univ : Finset X) hB
  rw [Finset.mem_singleton] at hA' hB'
  exact absurd (hA'.trans hB'.symm) hAB

/-! ### Small trees on `Fin n` -/

/-- The phylogenetic tree on the taxa `Fin k` carried by a tree `G` on the vertices `Fin n`, with
the leaf of taxon `i` at `leaf i`, once `leaf` is a bijection onto the vertices of degree one and
every other vertex has degree at least three. -/
noncomputable abbrev treeOn {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.IsTree) (leaf : Fin k → Fin n) (hleaf : ∀ i, G.degree (leaf i) = 1)
    (hbij : Function.Bijective fun i => (⟨leaf i, hleaf i⟩ : {v // G.degree v = 1}))
    (hdeg : ∀ v, G.degree v ≠ 1 → 3 ≤ G.degree v) : PhylogeneticTree (Fin k) :=
  ⟨Fin n, G, hG, Equiv.ofBijective _ hbij, hdeg⟩

/-! ### The star with four leaves -/

/-- Non-vacuity beyond the binary case: the star with centre `4` and leaves `0, 1, 2, 3`, whose
centre has degree four. -/
noncomputable abbrev fourStar : PhylogeneticTree (Fin 4) :=
  treeOn (SimpleGraph.starGraph 4) (SimpleGraph.isTree_starGraph 4) Fin.castSucc (by decide)
    (by decide) (by decide)

/-- The star with four leaves is not binary: some vertex that is not a leaf has a degree other
than three. -/
theorem fourStar_not_binary : ¬ ∀ v, fourStar.G.degree v ≠ 1 → fourStar.G.degree v = 3 :=
  fun h => absurd (h 4 (by decide)) (by decide)

/-- The star with four leaves is a caterpillar. -/
theorem fourStar_isCaterpillar : fourStar.IsCaterpillar := by
  have key : ∀ v : Fin 5, (SimpleGraph.starGraph (4 : Fin 5)).degree v ≠ 1 →
      ∃ w, (SimpleGraph.starGraph (4 : Fin 5)).Adj v w ∧
        (SimpleGraph.starGraph (4 : Fin 5)).degree w = 1 := by
    decide
  exact key

/-- The star with four leaves has no internal 3-star. -/
theorem fourStar_not_hasInternalSubtree_starGraph :
    ¬ fourStar.HasInternalSubtree (SimpleGraph.starGraph (0 : Fin 4)) := by
  rintro ⟨-, f, hf⟩
  have hcentre : ∀ v : Fin 5, (SimpleGraph.starGraph (4 : Fin 5)).degree v ≠ 1 → v = 4 := by
    decide
  obtain ⟨h0, h1⟩ := hf 0 1 (by decide)
  exact absurd (f.injective ((hcentre _ h0).trans (hcentre _ h1).symm)) (by decide)

/-- Regression: the star with four leaves has no internal subtree isomorphic to the graph on two
vertices with no edge. -/
theorem fourStar_not_hasInternalSubtree_bot :
    ¬ fourStar.HasInternalSubtree (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨hH, -⟩
  exact absurd (SimpleGraph.reachable_bot.1 (hH.connected.preconnected 0 1)) (by decide)

/-- The character on `Fin 4` with parts `{0, 1}` and `{2, 3}`. -/
def twoPairs : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact absurd rfl hAB | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- The centre of the star lies on the path between the leaves of `0` and `1`. -/
theorem centre_mem_spanningVertices_zero_one :
    (4 : Fin 5) ∈ fourStar.spanningVertices {0, 1} :=
  ⟨0, by simp, 1, by simp,
    .cons (v := (4 : Fin 5)) (by decide) (.cons (by decide) .nil),
    (SimpleGraph.Walk.isPath_def _).2 (by decide), by decide⟩

/-- The centre of the star lies on the path between the leaves of `2` and `3`. -/
theorem centre_mem_spanningVertices_two_three :
    (4 : Fin 5) ∈ fourStar.spanningVertices {2, 3} :=
  ⟨2, by simp, 3, by simp,
    .cons (v := (4 : Fin 5)) (by decide) (.cons (by decide) .nil),
    (SimpleGraph.Walk.isPath_def _).2 (by decide), by decide⟩

/-- The character with parts `{0, 1}` and `{2, 3}` is not convex on the star with four leaves. -/
theorem fourStar_not_isConvex_twoPairs : ¬ fourStar.IsConvex twoPairs := by
  intro h
  have := h {0, 1} (by decide) {2, 3} (by decide) (by decide)
  exact Set.disjoint_left.mp this centre_mem_spanningVertices_zero_one
    centre_mem_spanningVertices_two_three

/-! ### The quartet tree, and the empty set of characters -/

/-- The quartet tree with leaves `0, 1, 2, 3` and internal vertices `4` (beside `0` and `1`) and
`5` (beside `2` and `3`). -/
def quartetGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 4), s(1, 4), s(4, 5), s(2, 5), s(3, 5)}

instance instDecidableRelQuartetGraphAdj : DecidableRel quartetGraph.Adj := fun a b =>
  decidable_of_iff
    (s(a, b) ∈ ({s(0, 4), s(1, 4), s(4, 5), s(2, 5), s(3, 5)} : Finset (Sym2 (Fin 6))) ∧ a ≠ b)
    (by simp [quartetGraph])

theorem quartetGraph_isTree : quartetGraph.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.2
    ⟨by decide, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card]; decide⟩

/-- The quartet tree as a phylogenetic tree on four taxa, the leaf of taxon `i` being `i`. -/
noncomputable abbrev quartetTree : PhylogeneticTree (Fin 4) :=
  treeOn quartetGraph quartetGraph_isTree (Fin.castLE (by omega)) (by decide) (by decide)
    (by decide)

/-- The empty set of characters does not define the star with four leaves. -/
theorem fourStar_not_isDefinedBy_empty : ¬ fourStar.IsDefinedBy ∅ := by
  rintro ⟨-, h⟩
  obtain ⟨e, -⟩ := h quartetTree (by simp)
  have hq : ∀ v : Fin 6, quartetGraph.degree v ≠ 4 := by decide
  have hcentre : (SimpleGraph.starGraph (4 : Fin 5)).degree 4 = 4 := by decide
  exact hq _ ((e.symm.degree_eq 4).trans hcentre)

/-! ### The snowflake -/

instance instDecidableRelSnowflakeAdj : DecidableRel snowflake.Adj := fun a b =>
  decidable_of_iff
    (s(a, b) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5), s(2, 6), s(2, 7), s(3, 8),
      s(3, 9)} : Finset (Sym2 (Fin 10))) ∧ a ≠ b)
    (by simp [snowflake])

theorem snowflake_isTree : snowflake.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.2
    ⟨by decide, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card]; decide⟩

/-- The snowflake as a phylogenetic tree on six taxa, the leaf of taxon `i` being `i + 4`. -/
noncomputable abbrev snowflakeTree : PhylogeneticTree (Fin 6) :=
  treeOn snowflake snowflake_isTree (Fin.natAdd 4) (by decide) (by decide) (by decide)

/-- The snowflake, with its six leaves labelled, has an internal 3-star. -/
theorem snowflakeTree_hasInternalSubtree_starGraph :
    snowflakeTree.HasInternalSubtree (SimpleGraph.starGraph (0 : Fin 4)) := by
  have hadj : ∀ a b : Fin 4, (SimpleGraph.starGraph (0 : Fin 4)).Adj a b →
      snowflake.Adj (Fin.castLE (show 4 ≤ 10 by omega) a)
        (Fin.castLE (show 4 ≤ 10 by omega) b) := by
    decide
  have hint : ∀ a b : Fin 4, (SimpleGraph.starGraph (0 : Fin 4)).Adj a b →
      snowflake.degree (Fin.castLE (show 4 ≤ 10 by omega) a) ≠ 1 ∧
        snowflake.degree (Fin.castLE (show 4 ≤ 10 by omega) b) ≠ 1 := by
    decide
  exact ⟨SimpleGraph.isTree_starGraph 0, ⟨⟨Fin.castLE (show 4 ≤ 10 by omega),
    fun {a b} h => hadj a b h⟩, Fin.castLE_injective (show 4 ≤ 10 by omega)⟩, hint⟩

/-- For a tree $H$, for instance the snowflake or the 3-star, a phylogenetic tree has an internal
subtree isomorphic to $H$ exactly when some copy of $H$ in it has internal edges only. -/
theorem hasInternalSubtree_iff_of_isTree {X : Type} {W : Type*} (T : PhylogeneticTree X)
    {H : SimpleGraph W} (hH : H.IsTree) :
    T.HasInternalSubtree H ↔
      ∃ f : H.Copy T.G, ∀ a b, H.Adj a b → T.G.degree (f a) ≠ 1 ∧ T.G.degree (f b) ≠ 1 :=
  and_iff_right hH

/-- The snowflake case of `hasInternalSubtree_iff_of_isTree`. -/
example {X : Type} (T : PhylogeneticTree X) :
    T.HasInternalSubtree snowflake ↔
      ∃ f : snowflake.Copy T.G, ∀ a b, snowflake.Adj a b →
        T.G.degree (f a) ≠ 1 ∧ T.G.degree (f b) ≠ 1 :=
  hasInternalSubtree_iff_of_isTree T snowflake_isTree

/-- The snowflake, with its six leaves labelled, is not a caterpillar. -/
theorem snowflakeTree_not_isCaterpillar : ¬ snowflakeTree.IsCaterpillar := by
  have hcentre : ∀ w : Fin 10, snowflake.Adj 0 w → snowflake.degree w ≠ 1 := by decide
  have hdeg : snowflake.degree 0 ≠ 1 := by decide
  intro h
  obtain ⟨w, hw, hw1⟩ := h (0 : Fin 10) hdeg
  exact hcentre w hw hw1

/-! ### Two taxa -/

/-- Both vertices of the edge on the vertices `0` and `1` are leaves. -/
theorem edgeTree_degree_eq_one :
    ∀ i : Fin 2, (SimpleGraph.starGraph (0 : Fin 2)).degree i = 1 := by
  decide

/-- The single edge on the vertices `0` and `1`, both leaves, as a binary phylogenetic tree on the
taxa `0` and `1`. -/
noncomputable def edgeTree : UnrootedBinaryTree (Fin 2) :=
  ⟨Fin 2, SimpleGraph.starGraph 0, SimpleGraph.isTree_starGraph 0,
    Equiv.ofBijective (fun i => ⟨i, edgeTree_degree_eq_one i⟩) (by decide),
    fun v hv => absurd (edgeTree_degree_eq_one v) hv⟩

/-- Every binary phylogenetic tree on the taxa `0` and `1` is defined by a set of at most three
characters. -/
theorem isDefinedByAtMost_three_fin_two (T : UnrootedBinaryTree (Fin 2)) :
    (T : PhylogeneticTree (Fin 2)).IsDefinedByAtMost 3 := by
  by_contra h
  have := ((isDefinedByAtMost_characterization_of_card_le_two (X := Fin 2) (by simp)).1 T).2.2.2.1 h
  simp at this

/-- The single edge on the taxa `0` and `1` is defined by a set of at most three characters. -/
example : (edgeTree : PhylogeneticTree (Fin 2)).IsDefinedByAtMost 3 :=
  isDefinedByAtMost_three_fin_two edgeTree

end Domains.Biology.Phylogenetics.DefiningCharacters.Tests
