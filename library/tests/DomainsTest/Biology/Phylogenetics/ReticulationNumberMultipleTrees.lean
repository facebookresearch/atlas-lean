/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees
import Mathlib.Data.Fin.VecNotation

/-! Tests for the reticulation number of a set of trees: the three rooted binary trees on the taxa
`0, 1, 2` and a phylogenetic network with eight vertices and one reticulation of in-degree three
that displays all of them, so that their reticulation number is at most two; a network without
reticulations that does not display another tree; caterpillars; a rooted agreement subtree on two
taxa; and an acyclic agreement forest of two of the trees with an outgroup, so that their maximum
acyclic agreement forest has at most two components. -/

namespace DomainsTest.Biology.Phylogenetics.ReticulationNumberMultipleTrees

open Domains.Biology.Phylogenetics.ReticulationNumberMultipleTrees
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)
open Digraph.SecondNeighborhood (outDegree)
open MathlibExt.Biology.Phylogenetics.TreeCount

/-! ### Three trees on three taxa -/

/-- The tree `((0, 1), 2)`. -/
private def t₁ : PlaneTree.On (Finset.univ : Finset (Fin 3)) :=
  ⟨.node (.node (.leaf 0) (.leaf 1)) (.leaf 2), by decide⟩

/-- The tree `((0, 2), 1)`. -/
private def t₂ : PlaneTree.On (Finset.univ : Finset (Fin 3)) :=
  ⟨.node (.node (.leaf 0) (.leaf 2)) (.leaf 1), by decide⟩

/-- The tree `(0, (1, 2))`. -/
private def t₃ : PlaneTree.On (Finset.univ : Finset (Fin 3)) :=
  ⟨.node (.leaf 0) (.node (.leaf 1) (.leaf 2)), by decide⟩

-- The clusters of `((0, 1), 2)`.
example : treeClusters t₁.1 = {{0, 1, 2}, {0, 1}, {0}, {1}, {2}} := by decide

/-! ### The network

Vertices: the root `0`, tree nodes `1, 2, 3`, the reticulation `4` with parents `0`, `2` and `3`,
and the leaves `5, 6, 7` of the taxa `0, 1, 2`. Arcs: `0 → 1`, `0 → 4`, `1 → 2`, `1 → 3`,
`2 → 6`, `2 → 4`, `3 → 7`, `3 → 4`, `4 → 5`. -/

/-- The arcs of the network, as pairs of vertices. -/
private def arcList : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 4), (1, 2), (1, 3), (2, 6), (2, 4), (3, 7), (3, 4), (4, 5)]

/-- The directed graph of the arcs. -/
private def arcs : Digraph (Fin 8) := ⟨fun u v => (u, v) ∈ arcList⟩

private instance instDecidableRelArcsAdj : DecidableRel arcs.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ arcList))

/-- The network on the taxa `0, 1, 2`. -/
private def net : Network (Finset.univ : Finset (Fin 3)) where
  size := 8
  graph := arcs
  root := 0
  leaf := ![5, 6, 7]

private theorem inDegree_arcs (v : Fin 8) : inDegree arcs v = Fintype.card {u // arcs.Adj u v} :=
  Nat.card_eq_fintype_card

private theorem outDegree_arcs (v : Fin 8) :
    outDegree arcs v = Fintype.card {w // arcs.Adj v w} := by
  rw [outDegree, ← Nat.card_coe_set_eq]
  exact Nat.card_eq_fintype_card (α := {w // arcs.Adj v w})

/-- Every arc goes from a smaller to a larger vertex. -/
private theorem arcs_lt : ∀ u v : Fin 8, arcs.Adj u v → u < v := by
  decide

-- There is no directed cycle, and the degrees and leaves are those of a phylogenetic network.
private theorem net_isNetwork : net.IsNetwork := by
  refine ⟨Digraph.isAcyclic_iff_wellFounded.2 (Subrelation.wf (fun {u v} h => arcs_lt u v h)
    wellFounded_lt), ?_, ?_, ?_, ?_, ?_⟩
  · intro a _ b _
    revert a b
    decide
  all_goals
    simp only [net, inDegree_arcs, outDegree_arcs]
    decide

-- The reticulation `4` has three parents: the reticulation number is `3 - 1 = 2`.
private theorem net_reticulations : net.reticulations = 2 := by
  simp only [Network.reticulations, net, inDegree_arcs]
  decide

/-- The switching that keeps the arc `s → 4` into the reticulation. -/
private def keep (s : Fin 8) : Fin 8 → Fin 8 := ![0, 0, 1, 1, s, 4, 2, 3]

-- Keeping `2 → 4` gives `((0, 1), 2)`; the root is left with the one child `1`, and the root is
-- removed.
private theorem net_displays₁ : net.Displays ⟦t₁⟧ :=
  ⟨t₁, rfl, keep 2, by simp only [Network.IsSwitching, net]; decide, by decide⟩

-- Keeping `3 → 4` gives `((0, 2), 1)`.
private theorem net_displays₂ : net.Displays ⟦t₂⟧ :=
  ⟨t₂, rfl, keep 3, by simp only [Network.IsSwitching, net]; decide, by decide⟩

-- Keeping `0 → 4` gives `(0, (1, 2))`.
private theorem net_displays₃ : net.Displays ⟦t₃⟧ :=
  ⟨t₃, rfl, keep 0, by simp only [Network.IsSwitching, net]; decide, by decide⟩

-- The three trees have reticulation number at most two.
example : reticulationNumber Finset.univ {⟦t₁⟧, ⟦t₂⟧, ⟦t₃⟧} ≤ 2 := by
  refine net_reticulations ▸ reticulationNumber_le net_isNetwork ?_
  rintro T (rfl | rfl | rfl)
  exacts [net_displays₁, net_displays₂, net_displays₃]

/-! ### A network without reticulations that does not display another tree

The tree `((0, 1), 2)` as a network: root `0`, the vertex `1` above the cherry, and the leaves
`2, 3, 4` of the taxa `0, 1, 2`. It does not display `((0, 2), 1)`. -/

/-- The clusters of a drawing with two subtrees: the labels of all its leaves, and the clusters of
each subtree. -/
private theorem treeClusters_node {β : Type} [DecidableEq β] (l r : PlaneTree β) :
    treeClusters (.node l r) =
      insert (l.leaves + r.leaves).toFinset (treeClusters l ∪ treeClusters r) := by
  simp only [treeClusters]
  rw [PlaneTree.nodes, Finset.biUnion_insert, Finset.union_biUnion, Finset.image_biUnion,
    Finset.image_biUnion, Finset.insert_eq]
  rfl

-- Exchanging the two subtrees of a vertex keeps the clusters, and `RootedBinaryTree.lift` passes
-- this to the tree.
/-- Two drawings of one tree on taxa in `Fin 3` have the same clusters. -/
private theorem treeClusters_eq_of_mk_eq {X : Finset (Fin 3)} {s u : PlaneTree.On X}
    (h : (⟦s⟧ : RootedBinaryTree X) = ⟦u⟧) : treeClusters s.1 = treeClusters u.1 := by
  refine congrArg (RootedBinaryTree.lift treeClusters fun {a b} hab => ?_) h
  induction hab with
  | root l r => rw [treeClusters_node, treeClusters_node, add_comm, Finset.union_comm]
  | left r hl ih => rw [treeClusters_node, treeClusters_node, ih, swap_leaves hl]
  | right l hr ih => rw [treeClusters_node, treeClusters_node, ih, swap_leaves hr]

/-- The arcs of the tree `((0, 1), 2)`. -/
private def treeArcList : List (Fin 5 × Fin 5) := [(0, 1), (0, 4), (1, 2), (1, 3)]

/-- The tree `((0, 1), 2)` as a network on the taxa `0, 1, 2`. -/
private def treeNet : Network (Finset.univ : Finset (Fin 3)) where
  size := 5
  graph := ⟨fun u v => (u, v) ∈ treeArcList⟩
  root := 0
  leaf := ![2, 3, 4]

/-- The parent of each vertex of `treeNet` other than the root. -/
private def treeParent : Fin 5 → Fin 5 := ![0, 0, 1, 1, 0]

example : ¬ treeNet.Displays ⟦t₂⟧ := by
  -- The only switching of `treeNet` keeps every arc.
  rintro ⟨t, ht, p, hp, hcl⟩
  have hparent : ∀ v : Fin 5, v ≠ 0 → p v = treeParent v := by
    have huniq : ∀ v u : Fin 5, v ≠ 0 → (u, v) ∈ treeArcList → u = treeParent v := by decide
    exact fun v hv => huniq v (p v) hv (hp v hv)
  have hstep : (fun w => if w = treeNet.root then treeNet.root else p w) =
      fun w => if w = treeNet.root then treeNet.root else treeParent w := by
    funext w
    by_cases hw : w = treeNet.root
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      exact hparent w hw
  have hbelow : treeNet.below p = treeNet.below treeParent := by
    funext v
    simp only [Network.below, hstep]
  rw [hbelow, treeClusters_eq_of_mk_eq ht] at hcl
  revert hcl
  decide

/-! ### Caterpillars and agreement -/

-- The caterpillar `C(0 {1 2})` of the numbering `0, 1, 2` is `(0, (1, 2))`, and its conjugate is
-- `(2, (1, 0))`.
example : caterpillar 1 ![(0 : Fin 3), 1, 2] = t₃.1 ∧
    caterpillar 1 (![(0 : Fin 3), 1, 2] ∘ Fin.rev) = .node (.leaf 2) (.node (.leaf 1) (.leaf 0)) :=
  ⟨rfl, rfl⟩

-- The tree `((0, 1), 2)` is a caterpillar: its shape has a tip as the second child of its root,
-- and a cherry as the first.
example : IsCaterpillar (⟦t₁⟧ : RootedBinaryTree (Finset.univ : Finset (Fin 3))) :=
  ⟨t₁, rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, trivial⟩⟩⟩

-- `((0, 1), 2)` and `((0, 2), 1)` agree on the taxa `0, 1`; restricted to all three taxa, the
-- clusters of the two drawings differ.
example : AgreeOn (⟦t₁⟧ : RootedBinaryTree (Finset.univ : Finset (Fin 3))) ⟦t₂⟧ {0, 1} :=
  ⟨Finset.subset_univ _, t₁, t₂, rfl, rfl, by decide⟩

example : restrictClusters t₁.1 Finset.univ ≠ restrictClusters t₂.1 Finset.univ := by decide

/-! ### An acyclic agreement forest of `((0, 1), 2)` and `((0, 2), 1)`

With the outgroup `ρ = none`, the parts `{ρ, 0, 2}` and `{1}` form an acyclic agreement forest
of the two trees, and the size of a maximum acyclic agreement forest is at most two. -/

/-- Whether a subtree meets `B` and has no child with all of `B` below it. -/
private def spanTest {β : Type} [DecidableEq β] (B : Finset β) : Option (PlaneTree β) → Bool
  | some (.leaf a) => decide ((PlaneTree.leaf a).leaves.toFinset ∩ B).Nonempty
  | some (.node l r) => decide ((PlaneTree.node l r).leaves.toFinset ∩ B).Nonempty &&
      !decide (B ⊆ l.leaves.toFinset) && !decide (B ⊆ r.leaves.toFinset)
  | none => false

/-- The addresses of `span` as a finite set. -/
private def spanFinset {β : Type} [DecidableEq β] (t : PlaneTree β) (B : Finset β) :
    Finset (List Bool) :=
  t.nodes.filter fun q => spanTest B (t.subtreeAt q) = true

private theorem span_eq_spanFinset {β : Type} [DecidableEq β] (t : PlaneTree β)
    (B : Finset β) : span t B = ↑(spanFinset t B) := by
  ext q
  rw [Finset.mem_coe, spanFinset, Finset.mem_filter, PlaneTree.mem_nodes_iff]
  change (∃ s, t.subtreeAt q = some s ∧ _ ∧ _) ↔ _
  rcases t.subtreeAt q with _ | ⟨a⟩ | ⟨l, r⟩ <;> simp [spanTest, and_assoc]

/-- Whether a subtree has all of `B` below it. -/
private def allBelow {β : Type} [DecidableEq β] (B : Finset β) : Option (PlaneTree β) → Bool
  | some s => decide (B ⊆ s.leaves.toFinset)
  | none => false

private theorem allBelow_iff {β : Type} [DecidableEq β] (B : Finset β)
    (o : Option (PlaneTree β)) :
    (∃ s, o = some s ∧ B ⊆ s.leaves.toFinset) ↔ allBelow B o = true := by
  cases o <;> simp [allBelow]

/-- `((0, 1), 2)` with the outgroup. -/
private def u₁ : PlaneTree (Option (Fin 3)) := withOutgroup t₁.1

/-- `((0, 2), 1)` with the outgroup. -/
private def u₂ : PlaneTree (Option (Fin 3)) := withOutgroup t₂.1

-- The subtree of `((0, 1), 2)` spanned by `{0, 1}` is the cherry: its root and its two leaves.
example : span t₁.1 {0, 1} = ↑({[false], [false, false], [false, true]} : Finset (List Bool)) := by
  rw [span_eq_spanFinset, Finset.coe_inj]
  decide

-- With the outgroup, the two trees restrict to the same tree `((0, 2), ρ)` on `{ρ, 0, 2}`, but
-- not to the same tree on all four labels.
example : restrictClusters u₁ {none, some 0, some 2} = restrictClusters u₂ {none, some 0, some 2} ∧
    restrictClusters u₁ (Finset.insertNone Finset.univ) ≠
      restrictClusters u₂ (Finset.insertNone Finset.univ) := by
  decide

/-- The part `{ρ, 0, 2}`. -/
private def B₁ : Finset (Option (Fin 3)) := {none, some 0, some 2}

/-- The part `{1}`. -/
private def B₂ : Finset (Option (Fin 3)) := {some 1}

/-- The partition `{ρ, 0, 2}`, `{1}` of the four labels. -/
private def forest : Finpartition (Finset.insertNone (Finset.univ : Finset (Fin 3))) where
  parts := {B₁, B₂}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | exact Finset.disjoint_left.2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- In both drawings, the root of the subtree spanned by `{1}` is no ancestor of the root of the
subtree spanned by `{ρ, 0, 2}`. -/
private theorem not_above : ∀ w ∈ [u₁, u₂], ∀ q ∈ spanFinset w B₂, ∀ q' ∈ spanFinset w B₁,
    allBelow B₂ (w.subtreeAt q) = true → allBelow B₁ (w.subtreeAt q') = true → ¬ q <+: q' := by
  decide

-- The forest is an acyclic agreement forest: the component `((0, 2), ρ)` is common to both trees,
-- and the leaf `1` hangs below it in each; so the maximum one has at most two components.
example : maafSize (⟦t₁⟧ : RootedBinaryTree (Finset.univ : Finset (Fin 3))) ⟦t₂⟧ ≤ 2 := by
  refine Nat.sInf_le ⟨t₁, t₂, rfl, rfl, forest, ⟨⟨?_, ?_⟩, ?_⟩, by decide⟩
  · intro B hB
    simp only [forest, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> decide
  · intro B hB B' hB' hne
    simp only [forest, Finset.mem_insert, Finset.mem_singleton] at hB hB'
    simp only [span_eq_spanFinset, Finset.disjoint_coe]
    rcases hB with rfl | rfl <;> rcases hB' with rfl | rfl <;>
      first | exact absurd rfl hne | exact ⟨Finset.disjoint_left.2 (by decide),
        Finset.disjoint_left.2 (by decide)⟩
  · intro IsSpanRoot Above
    -- Every arc of the graph of the forest goes from `{ρ, 0, 2}` to `{1}`.
    have harc : ∀ B B', B ∈ forest.parts → B' ∈ forest.parts → B ≠ B' →
        (Above u₁ B B' ∨ Above u₂ B B') → B = B₁ ∧ B' = B₂ := by
      intro B B' hB hB' hne habove
      simp only [forest, Finset.mem_insert, Finset.mem_singleton] at hB hB'
      rcases hB with rfl | rfl <;> rcases hB' with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨rfl, rfl⟩
      · exfalso
        rcases habove with ⟨q, q', ⟨hq, hqa⟩, ⟨hq', hqa'⟩, hpre⟩ |
          ⟨q, q', ⟨hq, hqa⟩, ⟨hq', hqa'⟩, hpre⟩
        · rw [span_eq_spanFinset] at hq hq'
          exact not_above u₁ (by simp) q hq q' hq' ((allBelow_iff _ _).1 hqa)
            ((allBelow_iff _ _).1 hqa') hpre
        · rw [span_eq_spanFinset] at hq hq'
          exact not_above u₂ (by simp) q hq q' hq' ((allBelow_iff _ _).1 hqa)
            ((allBelow_iff _ _).1 hqa') hpre
      · exact absurd rfl hne
    intro B _ hcycle
    have key : ∀ a b, Relation.TransGen (fun B B' => B ∈ forest.parts ∧ B' ∈ forest.parts ∧
        B ≠ B' ∧ (Above u₁ B B' ∨ Above u₂ B B')) a b → a = B₁ ∧ b = B₂ := by
      intro a b h
      induction h with
      | single h => exact harc _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
      | tail _ h ih =>
        have := (harc _ _ h.1 h.2.1 h.2.2.1 h.2.2.2).1
        exact absurd (ih.2.symm.trans this) (by decide)
    have := key B B hcycle
    exact absurd (this.1.symm.trans this.2) (by decide)

end DomainsTest.Biology.Phylogenetics.ReticulationNumberMultipleTrees
