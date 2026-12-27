/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Order.Partition.Finpartition

/-!
# Agreement forests for rooted trees with polytomies

We model the two optimisation problems on the ATLAS page *Approximation and fixed-parameter
algorithms for nonbinary agreement forests*. Compatibility is tested on restricted clusters,
but disjointness and inheritance use the original edges. Both minima are attained.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.NonbinaryAgreementForest

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Splits

variable {α : Type*} [DecidableEq α]

/-- A rooted phylogenetic tree on a finite taxon set $X$ with a fresh leaf $ρ$ attached
above the old root. Its clusters form a hierarchy on $X ∪ \{ρ\}$ containing the old root
cluster $X$. Polytomies and a single original taxon are allowed, but $X$ cannot be empty. -/
structure Tree (X : Finset α) (ρ : α) where
  fresh : ρ ∉ X
  clusters : Finset (Finset α)
  hierarchy : IsHierarchy (insert ρ X) clusters
  original : X ∈ clusters

variable {X : Finset α} {ρ : α} (T U : Tree X ρ)

/-- The clusters of the restriction to a set $F$ of labels: all nonempty intersections
of original clusters with $F$, with repetitions suppressed. The empty restriction has none. -/
def Tree.restriction (F : Finset α) : Finset (Finset α) :=
  {C ∈ T.clusters.image (· ∩ F) | C.Nonempty}

/-- Restriction to a nonempty subset of the augmented leaf set gives a hierarchy on it. -/
theorem Tree.isHierarchy_restriction {F : Finset α} (hne : F.Nonempty) (hF : F ⊆ insert ρ X) :
    IsHierarchy F (T.restriction F) := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨_, T.hierarchy.1, Finset.inter_eq_right.mpr hF⟩, hne⟩, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hC
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨hn, Finset.inter_subset_right⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, T.hierarchy.2.2.1 a (hF ha),
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)⟩, Finset.singleton_nonempty a⟩
  · intro C hC D hD
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hD).1
    rcases T.hierarchy.2.2.2 A ha B hb with h | h | h
    · exact Or.inl (Finset.inter_subset_inter h (Finset.Subset.refl _))
    · exact Or.inr (Or.inl (Finset.inter_subset_inter h (Finset.Subset.refl _)))
    · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))

/-- A common refinement on labels $F$ is a hierarchy on $F$ containing every cluster
of both restrictions. The two restrictions need not be equal. -/
def HasCommonRefinement (F : Finset α) : Prop :=
  ∃ H, IsHierarchy F H ∧ T.restriction F ∪ U.restriction F ⊆ H

/-- On a nonempty subset of the augmented leaf set, there is a common refinement exactly
when every cluster of the first restriction is nested with or disjoint from every cluster
of the second. -/
theorem hasCommonRefinement_iff {F : Finset α} (hne : F.Nonempty) (hF : F ⊆ insert ρ X) :
    HasCommonRefinement T U F ↔ ∀ C ∈ T.restriction F, ∀ D ∈ U.restriction F,
      C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  constructor
  · rintro ⟨H, hH, hs⟩ C hC D hD
    exact hH.2.2.2 C (hs (Finset.mem_union_left _ hC)) D (hs (Finset.mem_union_right _ hD))
  · intro cross
    have ht := T.isHierarchy_restriction hne hF
    have hu := U.isHierarchy_restriction hne hF
    refine ⟨_, ⟨Finset.mem_union_left _ ht.1, ?_, fun a ha =>
      Finset.mem_union_left _ (ht.2.2.1 a ha), ?_⟩, Finset.Subset.refl _⟩
    · intro C hC
      exact (Finset.mem_union.mp hC).elim (ht.2.1 C) (hu.2.1 C)
    · intro C hC D hD
      rcases Finset.mem_union.mp hC with hc | hc <;> rcases Finset.mem_union.mp hD with hd | hd
      · exact ht.2.2.2 _ hc _ hd
      · exact cross _ hc _ hd
      · rcases cross _ hd _ hc with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · exact hu.2.2.2 _ hc _ hd

/-- Whenever the restrictions have a common refinement on $F$, they have a binary one. -/
theorem HasCommonRefinement.exists_binary {T U : Tree X ρ} {F : Finset α}
    (h : HasCommonRefinement T U F) :
    ∃ H, IsBinaryHierarchy F H ∧ T.restriction F ∪ U.restriction F ⊆ H := by
  obtain ⟨K, hk, hs⟩ := h
  obtain ⟨H, hb, hsub⟩ := exists_isBinaryHierarchy_superset (hk.2.1 _ hk.1).1 hk.2.1 hk.2.2.2
  exact ⟨H, hb, hs.trans hsub⟩

/-- A singleton label of the augmented tree always admits a common refinement. -/
theorem hasCommonRefinement_singleton {a : α} (ha : a ∈ insert ρ X) :
    HasCommonRefinement T U {a} := by
  have hs := Finset.singleton_subset_iff.mpr ha
  have hn := Finset.singleton_nonempty a
  rw [hasCommonRefinement_iff T U hn hs]
  intro C hC D hD
  obtain ⟨hd, hd'⟩ := (U.isHierarchy_restriction hn hs).2.1 D hD
  rw [hd.subset_singleton_iff.mp hd']
  exact Or.inl (((T.isHierarchy_restriction hn hs).2.1 C hC).2)

/-- Edges of the minimal subtree spanning $F$, before suppression. An edge is named by its
child cluster and belongs to the span when $F$ meets both sides of the edge. -/
def Tree.spanEdges (F : Finset α) : Finset (Finset α) :=
  {C ∈ T.clusters | (C ∩ F).Nonempty ∧ ¬ F ⊆ C}

/-- The span of a singleton contains no edge. -/
@[simp] theorem Tree.spanEdges_singleton (a : α) : T.spanEdges {a} = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro C hC
  obtain ⟨_, ⟨x, hx⟩, hn⟩ := Finset.mem_filter.mp hC
  obtain ⟨hc, ha⟩ := Finset.mem_inter.mp hx
  exact hn (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp ha ▸ hc))

/-- An agreement forest partitions the augmented labels. Each part admits a common refinement,
and distinct parts have edge-disjoint spans in each input. Sharing a vertex is allowed. -/
def IsAgreementForest (P : Finpartition (insert ρ X)) : Prop :=
  (∀ F ∈ P.parts, HasCommonRefinement T U F) ∧
  ∀ F ∈ P.parts, ∀ G ∈ P.parts, F ≠ G →
    Disjoint (T.spanEdges F) (T.spanEdges G) ∧ Disjoint (U.spanEdges F) (U.spanEdges G)

/-- In the inheritance graph on parts, an arc from $F$ to $G$ requires a directed path
between their span roots using an edge of the span of $F$ in at least one input. In cluster
terms, the child cluster of such an edge contains all of $G$. -/
def inheritanceGraph (P : Finpartition (insert ρ X)) : Digraph P.parts where
  Adj F G := (∃ C ∈ T.spanEdges F, ↑G ⊆ C) ∨ (∃ C ∈ U.spanEdges F, ↑G ⊆ C)

/-- An acyclic agreement forest is an agreement forest whose inheritance graph has no
nonempty directed cycle. -/
def IsAcyclicAgreementForest (P : Finpartition (insert ρ X)) : Prop :=
  IsAgreementForest T U P ∧ (inheritanceGraph T U P).IsAcyclic

/-- The partition into singletons, including the root leaf, is an acyclic agreement forest. -/
theorem isAcyclicAgreementForest_bot : IsAcyclicAgreementForest T U ⊥ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro F hF
    obtain ⟨a, ha, rfl⟩ := Finpartition.mem_bot_iff.mp hF
    exact hasCommonRefinement_singleton T U ha
  · intro F hF G _ _
    obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hF
    simp
  · intro F path
    obtain ⟨G, e, _⟩ := Relation.TransGen.head'_iff.mp path
    obtain ⟨a, _, ha⟩ := Finpartition.mem_bot_iff.mp F.property
    simp [inheritanceGraph, ← ha] at e

/-- The nonbinary maximum agreement forest number is the least number of components minus one. -/
noncomputable def mafNumber : ℕ :=
  sInf {k | ∃ P, IsAgreementForest T U P ∧ P.parts.card - 1 = k}

/-- The nonbinary maximum acyclic agreement forest number is the least number of components
minus one among acyclic agreement forests. -/
noncomputable def maafNumber : ℕ :=
  sInf {k | ∃ P, IsAcyclicAgreementForest T U P ∧ P.parts.card - 1 = k}

/-- Both minima are attained, and the ordinary optimum is at most the acyclic one, which
is at most the number of original taxa. Costs count components minus one. -/
theorem optima_spec :
    (∃ P, IsAgreementForest T U P ∧ P.parts.card - 1 = mafNumber T U) ∧
    (∃ P, IsAcyclicAgreementForest T U P ∧ P.parts.card - 1 = maafNumber T U) ∧
    mafNumber T U ≤ maafNumber T U ∧ maafNumber T U ≤ X.card := by
  have hb := isAcyclicAgreementForest_bot T U
  have ha : ∃ P, IsAcyclicAgreementForest T U P ∧ P.parts.card - 1 = maafNumber T U :=
    Nat.sInf_mem (s := {k | ∃ P, IsAcyclicAgreementForest T U P ∧ P.parts.card - 1 = k})
      ⟨_, ⊥, hb, rfl⟩
  refine ⟨Nat.sInf_mem (s := {k | ∃ P, IsAgreementForest T U P ∧ P.parts.card - 1 = k})
    ⟨_, ⊥, hb.1, rfl⟩, ha, ?_, ?_⟩
  · obtain ⟨P, hp, he⟩ := ha
    exact Nat.sInf_le ⟨P, hp.1, he⟩
  · exact Nat.sInf_le ⟨⊥, hb, by simp [T.fresh]⟩

end Cslib.Bioinformatics.Phylogenetics.NonbinaryAgreementForest
