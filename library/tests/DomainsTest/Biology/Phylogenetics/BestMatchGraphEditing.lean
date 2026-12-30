/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.BestMatchGraphEditing

/-!
# Tests for best match graph editing by unsatisfiable relations

These examples check the definitions of
`Domains.Biology.Phylogenetics.BestMatchGraphEditing` on small cases: a tree with a prescribed
root partition, the convention for the family whose only block is the whole vertex set, edit sets
and forced edits for an injective colouring and for an arc between two genes of the same colour, a
complete run of top-down editing on two genes, the absence of runs on the empty vertex set, and a
partition that follows the choice rules on every vertex set with at least two elements.
-/

namespace DomainsTest.Biology.Phylogenetics.BestMatchGraphEditing

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted
open Domains.Biology.Phylogenetics.BestMatchGraphEditing
open scoped symmDiff

/-! ### Trees with a given root partition -/

-- The tree with clusters `{0, 1, 2}`, `{0, 1}` and the singletons has root partition
-- `{{0, 1}, {2}}`, and not the root partition `{{0}, {1}, {2}}` of the star tree.
example : HasRootPartition (Finset.univ : Finset (Fin 3)) {{0, 1}, {2}}
    {Finset.univ, {0, 1}, {0}, {1}, {2}} := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide

example : ¬ HasRootPartition (Finset.univ : Finset (Fin 3)) {{0}, {1}, {2}}
    {Finset.univ, {0, 1}, {0}, {1}, {2}} := by
  intro h
  have h0 := (h.2 {0}).mp (by decide)
  exact absurd (h0.2.2 {0, 1} (by decide) (by decide)) (by decide)

-- No tree has the root partition whose only block is the whole vertex set, so for that family
-- every ordered pair of vertices is an unsatisfiable relation.
example {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (G : Digraph α) (σ : α → S)
    (V : Finset α) : unsatisfiableRelations G σ V {V} = V ×ˢ V := by
  ext p
  rw [unsatisfiableRelations]
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _ H hH
  exact absurd ((hH.2 V).mp (Finset.mem_singleton_self V)).2.1 (fun h => h rfl)

/-! ### Edit sets and forced edits -/

-- The best match graph of a cluster system needs no edit to become its own best match graph.
example {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S) (V : Finset α)
    (H : Finset (Finset α)) : treeEditSet (bestMatchGraph H σ) σ V H = ∅ := by
  ext p
  rw [treeEditSet]
  simp

-- With an injective colouring every pair of distinct genes is a best match in every tree, so a
-- pair of distinct vertices is a forced edit exactly when it is a missing arc.
example {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S)
    (hσ : Function.Injective σ) (G : Digraph α) (V : Finset α) {x y : α} (hx : x ∈ V)
    (hy : y ∈ V) (hxy : x ≠ y) : (x, y) ∈ forcedEdits G σ V ↔ ¬ G.Adj x y := by
  have hbm : ∀ H : Finset (Finset α), (bestMatchGraph H σ).Adj x y :=
    fun H => ⟨hσ.ne hxy, fun y' hy' => by rw [hσ hy']⟩
  have hH : IsHierarchy V (insert V (∅ ∪ V.image ({·}))) :=
    isHierarchy_completion ⟨x, hx⟩ (by simp) (by simp)
  have hmem : ∀ H, (x, y) ∈ treeEditSet G σ V H ↔ ¬ G.Adj x y := by
    intro H
    rw [treeEditSet]
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h hG => h.2 ⟨fun _ => hbm H, fun _ => hG⟩,
      fun hG => ⟨⟨hx, hy⟩, fun h => hG (h.mpr (hbm H))⟩⟩
  rw [forcedEdits]
  simp only [Finset.mem_filter, Finset.mem_product, hmem]
  exact ⟨fun h => h.2 _ hH, fun hG => ⟨⟨hx, hy⟩, fun _ _ => hG⟩⟩

-- An arc between two genes of the same colour is in no best match graph, so it is a forced edit.
example {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S) (G : Digraph α)
    (V : Finset α) {x y : α} (hx : x ∈ V) (hy : y ∈ V) (hσ : σ x = σ y) (hG : G.Adj x y) :
    (x, y) ∈ forcedEdits G σ V := by
  rw [forcedEdits]
  simp only [Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨hx, hy⟩, fun H _ => ?_⟩
  rw [treeEditSet]
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hx, hy⟩, fun h => (h.mp hG).1 hσ⟩

/-! ### A run of top-down editing -/

-- On two genes, choosing the partition into singletons and stopping on each block is a run,
-- whatever the colouring and the digraph; it builds the tree with clusters `{0, 1}`, `{0}` and
-- `{1}`.
example (σ : Fin 2 → Bool) (G : Digraph (Fin 2)) :
    ∃ (G' : Digraph (Fin 2)) (M : Multiset (Finset (Fin 2 × Fin 2))),
      TopDownRun σ (fun _ _ _ => True) Finset.univ G G' {Finset.univ, {0}, {1}} M := by
  have htree : insert Finset.univ
      ((⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.biUnion fun B => {B}) =
        ({Finset.univ, {0}, {1}} : Finset (Finset (Fin 2))) := by
    decide
  rw [← htree]
  refine ⟨_, _, TopDownRun.split Finset.univ G ⊥ (by simp) trivial
    (fun _ => G ∆ ⟨fun x y => (x, y) ∈ unsatisfiableRelations G σ Finset.univ
      (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts⟩)
    (fun B => {B}) (fun _ => 0) ?_⟩
  intro B hB
  obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB
  exact TopDownRun.leaf x _

-- There is no run of top-down editing on the empty vertex set, whatever the rule for choosing
-- partitions.
example {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S)
    (A : Digraph α → (W : Finset α) → Finpartition W → Prop) (G G' : Digraph α)
    (H : Finset (Finset α)) (M : Multiset (Finset (α × α))) :
    ¬ TopDownRun σ A ∅ G G' H M := by
  intro h
  generalize hW : (∅ : Finset α) = W at h
  cases h with
  | leaf x _ => exact Finset.singleton_ne_empty x hW.symm
  | split W _ P hP _ _ _ _ _ =>
    subst hW
    rw [Finpartition.parts_eq_empty_iff.mpr Finset.bot_eq_empty.symm] at hP
    simp at hP

/-! ### The choice rules for consistent editing -/

-- On a vertex set with at least two elements, some partition into at least two blocks follows the
-- choice rules: one of least UR-cost.
example {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S) (G : Digraph α)
    (W : Finset α) (hW : 1 < W.card) :
    ∃ P : Finpartition W, 1 < P.parts.card ∧ ConsistentChoice σ G W P := by
  have hne : (Finset.univ.filter fun Q : Finpartition W => 1 < Q.parts.card).Nonempty :=
    ⟨⊥, by simpa [Finpartition.card_bot] using hW⟩
  obtain ⟨P, hP, hmin⟩ :=
    Finset.exists_min_image _ (fun Q : Finpartition W => urCost G σ W Q.parts) hne
  exact ⟨P, (Finset.mem_filter.mp hP).2,
    Or.inl fun Q hQ => hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)⟩

end DomainsTest.Biology.Phylogenetics.BestMatchGraphEditing
