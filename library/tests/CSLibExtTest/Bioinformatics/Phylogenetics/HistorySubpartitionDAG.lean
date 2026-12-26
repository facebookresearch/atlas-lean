/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Bioinformatics.Phylogenetics.HistorySubpartitionDAG

/-! Tests for history subpartition DAGs on the labels `0, 1, 2`: two histories of the tree
`((0, 1), 2)` whose cherry is labelled `0` in one and `1` in the other, their union, which is a
history sDAG containing both but is not a history, the leaves labelled by the clade union of the
root, which are reachable from it, and the history of a labelled tree. A tree whose two leaves are
both labelled `0` is not valid. -/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.HistorySubpartitionDAG

open Cslib.Bioinformatics.Phylogenetics.HistorySubpartitionDAG
open Cslib.Algorithms.Lean

/-- The subpartition of a node, empty for the universal ancestor. -/
private def subpart : SDAGNode (Fin 3) → Finset (Finset (Fin 3))
  | .ua => ∅
  | .node _ U => U

/-- The axioms of a history sDAG, with every condition over the finite node and edge sets. -/
private theorem isHistorySDAG_of {V : Finset (SDAGNode (Fin 3))}
    {E : Finset (SDAGNode (Fin 3) × SDAGNode (Fin 3))} (h₁ : SDAGNode.ua ∈ V)
    (h₂ : ∀ v ∈ V, IsSubpartition (subpart v)) (h₃ : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (h₄ : ∀ v ∈ V, Relation.ReflTransGen (Edge E) SDAGNode.ua v) (h₅ : ∀ e ∈ E, e.2 ≠ .ua)
    (h₆ : ∀ e ∈ E, cladeUnion e.2 ∈ subpart e.1 ∨ e.1 = .ua)
    (h₇ : ∀ v ∈ V, ∀ C ∈ subpart v, ∃ e ∈ E, e.1 = v ∧ cladeUnion e.2 = C) :
    IsHistorySDAG V E where
  ua_mem := h₁
  isSubpartition ℓ U hv := h₂ _ hv
  edge_mem := h₃
  reachable := h₄
  not_mem_to_ua v hv := h₅ _ hv rfl
  descends ℓ U w hw := (h₆ _ hw).resolve_right fun h => by cases h
  exists_descending ℓ U hv C hC := by
    obtain ⟨e, he, he1, he2⟩ := h₇ _ hv C hC
    exact ⟨e.2, he1 ▸ he, he2⟩

/-- A history, with the counts over the finite node set. -/
private theorem isHistory_of {V : Finset (SDAGNode (Fin 3))}
    {E : Finset (SDAGNode (Fin 3) × SDAGNode (Fin 3))} (h : IsHistorySDAG V E)
    (hua : (E.filter fun e => e.1 = SDAGNode.ua).card = 1)
    (hp : ∀ v ∈ V, ∀ C ∈ subpart v, (E.filter fun e => e.1 = v ∧ cladeUnion e.2 = C).card = 1) :
    IsHistory V E :=
  ⟨h, hua, fun _ _ hv C hC => hp _ hv C hC⟩

/-- The leaf with label `i`. -/
private def leafNode (i : Fin 3) : SDAGNode (Fin 3) := .node i ∅

/-- The root `(0, {{0, 1}, {2}})`. -/
private def rootNode₀ : SDAGNode (Fin 3) := .node 0 {{0, 1}, {2}}

/-- The cherry `{0, 1}` with label `i`. -/
private def cherry (i : Fin 3) : SDAGNode (Fin 3) := .node i {{0}, {1}}

/-- The nodes of the history with cherry label `i`. -/
private def nodesOf (i : Fin 3) : Finset (SDAGNode (Fin 3)) :=
  {.ua, rootNode₀, cherry i, leafNode 0, leafNode 1, leafNode 2}

/-- The edges of the history with cherry label `i`. -/
private def edgesOf (i : Fin 3) : Finset (SDAGNode (Fin 3) × SDAGNode (Fin 3)) :=
  {(.ua, rootNode₀), (rootNode₀, cherry i), (rootNode₀, leafNode 2), (cherry i, leafNode 0),
    (cherry i, leafNode 1)}

private theorem reach (i : Fin 3) :
    ∀ v ∈ nodesOf i, Relation.ReflTransGen (Edge (edgesOf i)) SDAGNode.ua v := by
  have e₁ : Edge (edgesOf i) .ua rootNode₀ := by simp [Edge, edgesOf]
  have e₂ : Edge (edgesOf i) rootNode₀ (cherry i) := by simp [Edge, edgesOf]
  have e₃ : Edge (edgesOf i) rootNode₀ (leafNode 2) := by simp [Edge, edgesOf]
  have e₄ : Edge (edgesOf i) (cherry i) (leafNode 0) := by simp [Edge, edgesOf]
  have e₅ : Edge (edgesOf i) (cherry i) (leafNode 1) := by simp [Edge, edgesOf]
  intro v hv
  simp only [nodesOf, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single e₁
  · exact (Relation.ReflTransGen.single e₁).tail e₂
  · exact ((Relation.ReflTransGen.single e₁).tail e₂).tail e₄
  · exact ((Relation.ReflTransGen.single e₁).tail e₂).tail e₅
  · exact (Relation.ReflTransGen.single e₁).tail e₃

private theorem isHistorySDAG_of_label (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    IsHistorySDAG (nodesOf i) (edgesOf i) := by
  rcases hi with rfl | rfl <;>
    exact isHistorySDAG_of (by decide) (by decide) (by decide) (reach _) (by decide)
      (by decide) (by decide)

-- The trees `((0, 1), 2)` with cherry labelled `0` and with cherry labelled `1` are histories.
example : IsHistory (nodesOf 0) (edgesOf 0) ∧ IsHistory (nodesOf 1) (edgesOf 1) :=
  ⟨isHistory_of (isHistorySDAG_of_label 0 (.inl rfl)) (by decide) (by decide),
    isHistory_of (isHistorySDAG_of_label 1 (.inr rfl)) (by decide) (by decide)⟩

-- Their union is a history sDAG (item 4) ...
example : IsHistorySDAG (nodesOf 0 ∪ nodesOf 1) (edgesOf 0 ∪ edgesOf 1) :=
  (isHistorySDAG_of_label 0 (.inl rfl)).union (isHistorySDAG_of_label 1 (.inr rfl))

-- ... but not a history: the leaf `0` has the two parents `cherry 0` and `cherry 1`.
example : ¬ IsHistory (nodesOf 0 ∪ nodesOf 1) (edgesOf 0 ∪ edgesOf 1) := by
  rw [((isHistorySDAG_of_label 0 (.inl rfl)).union
    (isHistorySDAG_of_label 1 (.inr rfl))).isHistory_iff]
  rintro ⟨ht, -⟩
  exact absurd (@ht (cherry 0) (cherry 1) (leafNode 0) (by decide) (by decide)) (by decide)

-- The history sDAG constructed from the two histories contains both of them (item 4).
example : {(nodesOf 0, edgesOf 0), (nodesOf 1, edgesOf 1)} ⊆
    containedHistories {(nodesOf 0, edgesOf 0), (nodesOf 1, edgesOf 1)} := by
  refine subset_containedHistories fun t ht => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact isHistory_of (isHistorySDAG_of_label 0 (.inl rfl)) (by decide) (by decide)
  · exact isHistory_of (isHistorySDAG_of_label 1 (.inr rfl)) (by decide) (by decide)

-- The leaves labelled `0`, `1` and `2`, the labels of the clade union `{0, 1, 2}` of the root, are
-- all reachable from the root (item 1).
example : ∀ ℓ : Fin 3, Relation.ReflTransGen (Edge (edgesOf 0)) rootNode₀ (.node ℓ ∅) := fun ℓ =>
  ((isHistorySDAG_of_label 0 (.inl rfl)).mem_cladeUnion_iff (by decide) (by decide) ℓ).1
    ((by decide : ∀ ℓ : Fin 3, ℓ ∈ cladeUnion rootNode₀) ℓ)

-- The history of the labelled tree `((0, 1), 2)` with internal labels `0`.
example : LabeledTree.historyOf
    (EulerTourTree.Tree.node (0 : Fin 3) [.node 0 [.node 0 [], .node 1 []], .node 2 []]) =
    (nodesOf 0, edgesOf 0) := by
  decide

-- A root with two leaves both labelled `0` is not a valid labelled tree.
example : ¬ LabeledTree.IsValid (EulerTourTree.Tree.node (0 : Fin 3) [.node 0 [], .node 0 []]) := by
  rintro ⟨-, h⟩
  simp [LabeledTree.leafLabels, LabeledTree.leafLabelsList] at h

end CSLibExtTest.Bioinformatics.Phylogenetics.HistorySubpartitionDAG
