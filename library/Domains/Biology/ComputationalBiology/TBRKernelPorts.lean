/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSmall
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Accounting for edges in an agreement forest

A split cuts the span of at most one part. At least one edge per part other than the root
part cuts no span. The additional edges in a span, beyond those of the binary tree induced
on its taxa, count attachment points with multiplicity.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D : Finset X} {r : X} {P : Finset (Finset X)}

theorem split_of_cluster (h : A ∈ clusterSet T r) : A ∈ edgeSplits T := by
  rw [← splitSet_eq_edgeSplits T r, splitSet]
  exact Finset.mem_union_left _ h

theorem cluster_of_split (h : A ∈ edgeSplits T) (hr : r ∉ A) : A ∈ clusterSet T r := by
  rw [← splitSet_eq_edgeSplits T r, splitSet, Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨D, hd, rfl⟩
  · exact h
  · exact absurd (Finset.mem_compl.mpr (notMem_of_mem_clusterSet T r hd)) hr

theorem Across.compl (h : Across A C) : Across Aᶜ C := by
  obtain ⟨u, hu⟩ := h.1
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp h.2
  rw [Finset.mem_inter] at hu
  exact ⟨⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr hv'⟩⟩,
    fun hs => Finset.mem_compl.mp (hs hu.1) hu.2⟩

open Classical in
noncomputable def spanSides (T : UnrootedBinaryTree X) (C : Finset X) :=
  (edgeSplits T).filter fun D => Across D C

theorem mem_spanSides : A ∈ spanSides T C ↔ A ∈ edgeSplits T ∧ Across A C := by
  simp [spanSides]

theorem spanSides_compl (h : A ∈ spanSides T C) : Aᶜ ∈ spanSides T C := by
  rw [mem_spanSides] at h ⊢
  exact ⟨compl_mem_edgeSplits h.1, h.2.compl⟩

theorem card_halves {F : Finset (Finset X)} (z : X) (hc : ∀ A ∈ F, Aᶜ ∈ F) :
    F.card = 2 * (F.filter fun A => z ∉ A).card := by
  have he : (F.filter fun A => z ∈ A) = (F.filter fun A => z ∉ A).image (·ᶜ) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ha, hz⟩
      exact ⟨Aᶜ, ⟨hc _ ha, by simp [hz]⟩, compl_compl A⟩
    · rintro ⟨B, ⟨hb, hz⟩, rfl⟩
      exact ⟨hc _ hb, Finset.mem_compl.mpr hz⟩
  have h := Finset.card_filter_add_card_filter_not (s := F) (fun A => z ∈ A)
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => compl_injective h)] at h
  omega

open Classical in
noncomputable def spanClusters (T : UnrootedBinaryTree X) (r : X) (C : Finset X) :=
  (clusterSet T r).filter fun A => Across A C

theorem mem_spanClusters : A ∈ spanClusters T r C ↔ A ∈ clusterSet T r ∧ Across A C := by
  simp [spanClusters]

theorem card_spanSides (T : UnrootedBinaryTree X) (r : X) (C : Finset X) :
    (spanSides T C).card = 2 * (spanClusters T r C).card := by
  have heq : (spanSides T C).filter (fun A => r ∉ A) = spanClusters T r C := by
    ext A
    rw [Finset.mem_filter, mem_spanSides, mem_spanClusters]
    exact ⟨fun h => ⟨cluster_of_split h.1.1 h.2, h.1.2⟩,
      fun h => ⟨⟨split_of_cluster h.1, h.2⟩, notMem_of_mem_clusterSet _ _ h.1⟩⟩
  rw [card_halves r (fun _ h => spanSides_compl h), heq]

theorem card_clusters (T : UnrootedBinaryTree X) (z : X) :
    (clusterSet T z).card + 3 = 2 * Fintype.card X := by
  have hc := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet T z)
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hc
  omega

/- The cluster closest to `A` separating it from a fixed external taxon. -/
theorem exists_envelope (T : UnrootedBinaryTree X) (hr : r ∉ A) (ha : A.Nonempty) :
    ∃ B ∈ clusterSet T r, A ⊆ B ∧ ∀ D ∈ clusterSet T r, A ⊆ D → B ⊆ D := by
  let H := (clusterSet T r).filter (A ⊆ ·)
  have hh := isBinaryHierarchy_clusterSet T r
  have hub : Finset.univ.erase r ∈ H := Finset.mem_filter.mpr ⟨hh.1,
    fun z hz => Finset.mem_erase.mpr ⟨fun h => hr (h ▸ hz), Finset.mem_univ z⟩⟩
  obtain ⟨B, hb, hmin⟩ := H.exists_min_image Finset.card ⟨_, hub⟩
  obtain ⟨hb, hab⟩ := Finset.mem_filter.mp hb
  refine ⟨B, hb, hab, fun D hd had => ?_⟩
  rcases hh.2.2.2.1 B hb D hd with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin D (Finset.mem_filter.mpr ⟨hd, had⟩))).ge
  · obtain ⟨z, hz⟩ := ha
    exact absurd (had hz) (Finset.disjoint_left.mp h (hab hz))

/- No split separating the parts more coarsely can meet another part on both sides. -/
theorem envelope_avoids_span (ha : A.Nonempty) (hb : B ∈ clusterSet T r) (hab : A ⊆ B)
    (hmin : ∀ D ∈ clusterSet T r, A ⊆ D → B ⊆ D) (hs : Separates T A C) : ¬ Across B C := by
  rintro ⟨⟨u, hu⟩, hsub⟩
  rw [Finset.mem_inter] at hu
  obtain ⟨v, hv, hnv⟩ := Finset.not_subset.mp hsub
  obtain ⟨z, hz⟩ := ha
  obtain ⟨D, hd, hi, ho⟩ := hs
  have hdb : D ⊆ B := by
    intro w hw
    by_contra hn
    exact not_four hd (split_of_cluster hb) (hi hz) (hab hz) hw hn
      (Finset.mem_compl.mp (ho hu.1)) hu.2 (Finset.mem_compl.mp (ho hv)) hnv
  have hd' := cluster_of_split hd (fun hr => notMem_of_mem_clusterSet T r hb (hdb hr))
  exact Finset.mem_compl.mp (ho hu.1) (hmin D hd' hi hu.2)

theorem envelope_ne (ha : A.Nonempty) (hb : B.Nonempty) (h : Separates T A B)
    (haC : A ⊆ C) (hbC : B ⊆ C)
    (hminA : ∀ D ∈ clusterSet T r, A ⊆ D → C ⊆ D)
    (hminB : ∀ D ∈ clusterSet T r, B ⊆ D → C ⊆ D) : False := by
  obtain ⟨D, hd, hi, ho⟩ := h
  by_cases hrd : r ∈ D
  · obtain ⟨z, hz⟩ := ha
    have hd' := cluster_of_split (compl_mem_edgeSplits hd) (r := r) (by simp [hrd])
    exact Finset.mem_compl.mp (hminB _ hd' ho (haC hz)) (hi hz)
  · obtain ⟨z, hz⟩ := hb
    exact Finset.mem_compl.mp (ho hz) (hminA _ (cluster_of_split hd hrd) hi (hbC hz))

theorem span_cluster_budget (T : UnrootedBinaryTree X) (r : X)
    (hp : ∀ A ∈ P, A.Nonempty) (hcov : ∀ z, ∃ A ∈ P, z ∈ A)
    (hsep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Separates T A B) :
    (∑ A ∈ P, (spanClusters T r A).card) + P.card + 2 ≤ 2 * Fintype.card X := by
  classical
  obtain ⟨A₀, h₀, hr⟩ := hcov r
  have ex : ∀ A ∈ P.erase A₀, ∃ B ∈ clusterSet T r, A ⊆ B ∧ ∀ D ∈ clusterSet T r,
      A ⊆ D → B ⊆ D := by
    intro A ha
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨_, _, hi, ho⟩ := hsep A ha A₀ h₀ hne
    exact exists_envelope T (fun h => Finset.mem_compl.mp (ho hr) (hi h)) (hp A ha)
  choose! f hf hsub hmin using ex
  have hinj : Set.InjOn f (P.erase A₀ : Finset (Finset X)) := by
    intro A ha B hb heq
    have ha' := Finset.mem_of_mem_erase ha
    have hb' := Finset.mem_of_mem_erase hb
    by_contra hne
    exact envelope_ne (hp A ha') (hp B hb') (hsep A ha' B hb' hne) (hsub A ha)
      (heq.symm ▸ hsub B hb) (hmin A ha)
      (fun D hd hs => heq.symm ▸ hmin B hb D hd hs)
  have hdis : Disjoint ((P.erase A₀).image f) (P.biUnion (spanClusters T r)) := by
    refine Finset.disjoint_left.mpr ?_
    intro B hb hb'
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨D, hd, hm⟩ := Finset.mem_biUnion.mp hb'
    obtain ⟨_, hac⟩ := mem_spanClusters.mp hm
    by_cases had : A = D
    · exact hac.2 (had ▸ hsub A ha)
    · have ha' := Finset.mem_of_mem_erase ha
      exact envelope_avoids_span (hp A ha') (hf A ha) (hsub A ha) (hmin A ha)
        (hsep A ha' D hd had) hac
  have hpair : (P : Set (Finset X)).PairwiseDisjoint (spanClusters T r) := by
    intro A ha B hb hne
    refine Finset.disjoint_left.mpr ?_
    intro D hd hd'
    obtain ⟨he, ha'⟩ := mem_spanClusters.mp hd
    exact (hsep A ha B hb hne).not_across (split_of_cluster he) ha' (mem_spanClusters.mp hd').2
  have htotal : (P.erase A₀).image f ∪ P.biUnion (spanClusters T r) ⊆ clusterSet T r := by
    intro D hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp h
      exact hf _ ha
    · obtain ⟨A, _, hh⟩ := Finset.mem_biUnion.mp h
      exact (mem_spanClusters.mp hh).1
  have hle := Finset.card_le_card htotal
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_iff.mpr hinj,
    Finset.card_erase_of_mem h₀, Finset.card_biUnion hpair] at hle
  have := card_clusters T r
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
