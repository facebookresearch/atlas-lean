/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPorts
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Restricted splits of an agreement component

Rooting at a taxon of the component, the edges of its span trace out a binary hierarchy.
Agreement identifies these hierarchies in both trees. The fibre over a cluster records the
edges that coalesce into one edge on suppressing vertices of degree two.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D : Finset X} {r : X}

noncomputable def traces (T : UnrootedBinaryTree X) (r : X) (C : Finset X) :=
  (spanClusters T r C).image (· ∩ C)

noncomputable def lifts (T : UnrootedBinaryTree X) (C A : Finset X) :=
  (edgeSplits T).filter fun D => D ∩ C = A

theorem mem_lifts : D ∈ lifts T C A ↔ D ∈ edgeSplits T ∧ D ∩ C = A := by simp [lifts]

theorem mem_traces (hr : r ∈ C) : A ∈ traces T r C ↔
    A.Nonempty ∧ A ⊆ C ∧ r ∉ A ∧ Separates T A (C \ A) := by
  constructor
  · intro h
    obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hd, hcr⟩ := mem_spanClusters.mp hd
    have e : D ∩ C = C ∩ D := Finset.inter_comm _ _
    refine ⟨e.symm ▸ hcr.1, Finset.inter_subset_right,
      fun hz => notMem_of_mem_clusterSet _ _ hd (Finset.mem_inter.mp hz).1,
      D, split_of_cluster hd, Finset.inter_subset_left, ?_⟩
    intro z hz
    obtain ⟨hz, hn⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_compl.mpr fun h => hn (Finset.mem_inter.mpr ⟨h, hz⟩)
  · rintro ⟨⟨z, hz⟩, hac, hn, D, hd, hi, ho⟩
    have hrD := Finset.mem_compl.mp (ho (Finset.mem_sdiff.mpr ⟨hr, hn⟩))
    refine Finset.mem_image.mpr ⟨D, mem_spanClusters.mpr ⟨cluster_of_split hd hrD,
      ⟨z, Finset.mem_inter.mpr ⟨hac hz, hi hz⟩⟩, fun e => hrD (e hr)⟩, ?_⟩
    refine Finset.Subset.antisymm (fun y hy => ?_) (Finset.subset_inter hi hac)
    rw [Finset.mem_inter] at hy
    by_contra h
    exact Finset.mem_compl.mp (ho (Finset.mem_sdiff.mpr ⟨hy.2, h⟩)) hy.1

theorem PairsAgree.traces_eq (hag : PairsAgree T T' C) (hr : r ∈ C) :
    traces T r C = traces T' r C := by
  have sub : ∀ {U V : UnrootedBinaryTree X}, PairsAgree U V C → traces U r C ⊆ traces V r C := by
    intro U V h A ha
    rw [mem_traces hr] at ha ⊢
    obtain ⟨hne, hsub, hn, hs⟩ := ha
    exact ⟨hne, hsub, hn, separates_of_agree h.symm hsub Finset.sdiff_subset
      Finset.sdiff_disjoint.symm hne ⟨r, Finset.mem_sdiff.mpr ⟨hr, hn⟩⟩ hs⟩
  exact Finset.Subset.antisymm (sub hag) (sub hag.symm)

theorem lifts_nonempty (ha : A ∈ traces T r C) : (lifts T C A).Nonempty := by
  obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨D, mem_lifts.mpr ⟨split_of_cluster (mem_spanClusters.mp hd).1, rfl⟩⟩

theorem lift_in_span (hr : r ∈ C) (ha : A ∈ traces T r C) (hd : D ∈ lifts T C A) :
    D ∈ spanClusters T r C := by
  obtain ⟨hn, -, hnr, -⟩ := (mem_traces hr).mp ha
  obtain ⟨hd, he⟩ := mem_lifts.mp hd
  have hrD : r ∉ D := fun h => hnr (he ▸ Finset.mem_inter.mpr ⟨h, hr⟩)
  refine mem_spanClusters.mpr ⟨cluster_of_split hd hrD, ?_, fun h => hrD (h hr)⟩
  rwa [Finset.inter_comm, he]

/- The smallest lift of a trace. -/
def LowLift (T : UnrootedBinaryTree X) (C A D : Finset X) : Prop :=
  D ∈ lifts T C A ∧ ∀ E ∈ lifts T C A, D ⊆ E

/- The largest lift of a trace. -/
def HighLift (T : UnrootedBinaryTree X) (C A D : Finset X) : Prop :=
  D ∈ lifts T C A ∧ ∀ E ∈ lifts T C A, E ⊆ D

theorem low_lift (hr : r ∈ C) (ha : A ∈ traces T r C) : ∃ D, LowLift T C A D := by
  obtain ⟨hn, hsub, hnr, -⟩ := (mem_traces hr).mp ha
  obtain ⟨D, hd, hi, hmin⟩ := exists_envelope T hnr hn
  have h : ∀ E ∈ lifts T C A, D ⊆ E := by
    intro E he
    apply hmin E (mem_spanClusters.mp (lift_in_span hr ha he)).1
    rw [← (mem_lifts.mp he).2]
    exact Finset.inter_subset_left
  obtain ⟨E, he⟩ := lifts_nonempty ha
  have heq : D ∩ C = A := Finset.Subset.antisymm
    ((Finset.inter_subset_inter (h _ he) le_rfl).trans (mem_lifts.mp he).2.le)
    (Finset.subset_inter hi hsub)
  exact ⟨D, mem_lifts.mpr ⟨split_of_cluster hd, heq⟩, h⟩

theorem child_traces (hr : r ∈ C) (ha : A ∈ traces T r C) (hn : 1 < A.card)
    (hl : LowLift T C A D) : ∃ U V, U ∈ edgeSplits T ∧ V ∈ edgeSplits T ∧
      Disjoint U V ∧ U ∪ V = D ∧ U ∩ C ∈ traces T r C ∧ V ∩ C ∈ traces T r C ∧
      HighLift T C (U ∩ C) U ∧ HighLift T C (V ∩ C) V := by
  obtain ⟨hs, he⟩ := mem_lifts.mp hl.1
  have hd := lift_in_span hr ha hl.1
  have hnr := notMem_of_mem_clusterSet _ _ (mem_spanClusters.mp hd).1
  have hac : A ⊆ D := he ▸ Finset.inter_subset_left
  obtain ⟨U, hu, V, hv, huv, h⟩ := split_children hs (hn.trans_le (Finset.card_le_card hac))
  have sub : ∀ {B E : Finset X}, B ∈ edgeSplits T → E ∈ edgeSplits T → Disjoint B E →
      B ∪ E = D → B ∩ C ∈ traces T r C ∧ HighLift T C (B ∩ C) B := by
    intro B E hb he' hbe hde
    have hbd : B ⊆ D := hde ▸ Finset.subset_union_left
    have hed : E ⊆ D := hde ▸ Finset.subset_union_right
    have hbr : r ∉ B := fun h => hnr (hbd h)
    have hbn : (C ∩ B).Nonempty := by
      by_contra h0
      have hec : E ∩ C = A := by
        rw [← he, ← hde, Finset.union_inter_distrib_right, Finset.inter_comm B,
          Finset.not_nonempty_iff_eq_empty.mp h0, Finset.empty_union]
      obtain ⟨b, hbb⟩ := nonempty_of_mem_edgeSplits hb
      exact Finset.disjoint_left.mp hbe hbb (hl.2 E (mem_lifts.mpr ⟨he', hec⟩) (hbd hbb))
    have htr : B ∩ C ∈ traces T r C := Finset.mem_image_of_mem _ (mem_spanClusters.mpr
      ⟨cluster_of_split hb hbr, hbn, fun h => hbr (h hr)⟩)
    refine ⟨htr, mem_lifts.mpr ⟨hb, rfl⟩, ?_⟩
    intro F hf
    have hf' := (mem_spanClusters.mp (lift_in_span hr htr hf)).1
    have hfe := (mem_lifts.mp hf).2
    obtain ⟨z, hz⟩ := hbn
    rw [Finset.mem_inter] at hz
    have hzf : z ∈ F := by
      have hm : z ∈ F ∩ C := by rw [hfe]; exact Finset.mem_inter.mpr hz.symm
      exact (Finset.mem_inter.mp hm).1
    rcases (isBinaryHierarchy_clusterSet T r).2.2.2.1 F hf' E
        (cluster_of_split he' (fun hr' => hnr (hed hr'))) with h₁ | h₁ | h₁
    · exact (Finset.disjoint_left.mp hbe hz.2 (h₁ hzf)).elim
    · have hEA : A ⊆ B := by
        intro y hy
        have hyc : y ∈ C := (mem_traces hr |>.mp ha).2.1 hy
        have hyd := hac hy
        rw [← hde, Finset.mem_union] at hyd
        rcases hyd with hyb | hye
        · exact hyb
        · exact (Finset.mem_inter.mp (hfe ▸ Finset.mem_inter.mpr ⟨h₁ hye, hyc⟩ : y ∈ B ∩ C)).1
      have heq : B ∩ C = A := Finset.Subset.antisymm
        ((Finset.inter_subset_inter hbd le_rfl).trans he.le)
        (Finset.subset_inter hEA ((mem_traces hr).mp ha).2.1)
      obtain ⟨v, hee⟩ := nonempty_of_mem_edgeSplits he'
      exact (Finset.disjoint_right.mp hbe hee (hl.2 B (mem_lifts.mpr ⟨hb, heq⟩) (hed hee))).elim
    · rcases (isBinaryHierarchy_clusterSet T r).2.2.2.1 F hf' D (mem_spanClusters.mp hd).1 with
        h₂ | h₂ | h₂
      · intro y hy
        have hyd := h₂ hy
        rw [← hde, Finset.mem_union] at hyd
        exact hyd.resolve_right (Finset.disjoint_left.mp h₁ hy)
      · obtain ⟨v, hee⟩ := nonempty_of_mem_edgeSplits he'
        exact (Finset.disjoint_right.mp h₁ hee (h₂ (hed hee))).elim
      · exact (Finset.disjoint_left.mp h₂ hzf (hbd hz.2)).elim
  have h₁ := sub hu hv huv h
  have h₂ := sub hv hu huv.symm ((Finset.union_comm _ _).trans h)
  exact ⟨U, V, hu, hv, huv, h, h₁.1, h₂.1, h₁.2, h₂.2⟩

theorem traces_binary (hr : r ∈ C) (hc : 1 < C.card) :
    IsBinaryHierarchy (C.erase r) (traces T r C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (mem_traces hr).mpr ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr]; omega),
      Finset.erase_subset _ _, Finset.notMem_erase _ _, ?_⟩
    apply Separates.symm
    exact (separates_singleton T (x := r) (Finset.notMem_erase r C)).mono
      (by intro z hz; simp at hz; simp; grind) le_rfl
  · intro A ha
    obtain ⟨hn, hs, hnr, -⟩ := (mem_traces hr).mp ha
    exact ⟨hn, fun z hz => Finset.mem_erase.mpr ⟨fun e => hnr (e ▸ hz), hs hz⟩⟩
  · intro z hz
    rw [Finset.mem_erase] at hz
    exact (mem_traces hr).mpr ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hz.2,
      by simp [hz.1.symm], separates_singleton T (by simp)⟩
  · intro A ha B hb
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp hb
    rcases (isBinaryHierarchy_clusterSet T r).2.2.2.1 U (mem_spanClusters.mp hu).1
        V (mem_spanClusters.mp hv).1 with h | h | h
    · exact Or.inl (Finset.inter_subset_inter h le_rfl)
    · exact Or.inr (Or.inl (Finset.inter_subset_inter h le_rfl))
    · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))
  · intro A ha hn
    obtain ⟨D, hd⟩ := low_lift hr ha
    obtain ⟨U, V, -, -, hdis, hu, h₁, h₂, -⟩ := child_traces hr ha hn hd
    exact ⟨_, h₁, _, h₂, hdis.mono Finset.inter_subset_left Finset.inter_subset_left,
      by rw [← Finset.union_inter_distrib_right, hu, (mem_lifts.mp hd.1).2]⟩

theorem card_traces (T : UnrootedBinaryTree X) (hr : r ∈ C) (hc : 1 < C.card) :
    (traces T r C).card + 3 = 2 * C.card := by
  have := IsBinaryHierarchy.card_add_one (traces_binary (T := T) hr hc)
  rw [Finset.card_erase_of_mem hr] at this
  omega

theorem span_lift_count (T : UnrootedBinaryTree X) (hr : r ∈ C) :
    ∑ A ∈ traces T r C, (lifts T C A).card = (spanClusters T r C).card := by
  have hu : (traces T r C).biUnion (lifts T C) = spanClusters T r C := by
    ext D
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨_, ha, hd⟩ => lift_in_span hr ha hd, fun hd => ?_⟩
    exact ⟨D ∩ C, Finset.mem_image_of_mem _ hd,
      mem_lifts.mpr ⟨split_of_cluster (mem_spanClusters.mp hd).1, rfl⟩⟩
  have hd : (traces T r C : Set (Finset X)).PairwiseDisjoint (lifts T C) := by
    intro A ha B hb hne
    exact Finset.disjoint_left.mpr fun _ h h' => hne
      ((mem_lifts.mp h).2.symm.trans (mem_lifts.mp h').2)
  rw [← hu, Finset.card_biUnion hd]

/- Number of attachments incident to a part, counting multiplicities, with a singleton
accounted for by one attachment. -/
noncomputable def ports (T : UnrootedBinaryTree X) (C : Finset X) : ℕ :=
  (spanSides T C).card / 2 + 3 - 2 * C.card

theorem ports_span (T : UnrootedBinaryTree X) (r : X) (C : Finset X) :
    ports T C + 2 * C.card = (spanClusters T r C).card + 3 := by
  have h : 2 * C.card ≤ (spanClusters T r C).card + 3 := by
    by_cases hc : 1 < C.card
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      have h₁ : (traces T z C).card ≤ (spanClusters T z C).card := Finset.card_image_le
      have h₂ := card_spanSides T r C
      have h₃ := card_spanSides T z C
      have h₄ := card_traces T hz hc
      omega
    · omega
  unfold ports
  rw [card_spanSides T r]
  omega

theorem ports_singleton (T : UnrootedBinaryTree X) (z : X) : ports T {z} = 1 := by
  have he : spanSides T {z} = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun D hd => ?_
    obtain ⟨_, ⟨y, hy⟩, hn⟩ := mem_spanSides.mp hd
    simp only [Finset.mem_inter, Finset.mem_singleton] at hy
    exact hn (Finset.singleton_subset_iff.mpr (hy.1 ▸ hy.2))
  simp [ports, he]

theorem ports_sum (T : UnrootedBinaryTree X) (hr : r ∈ C) (hc : 1 < C.card) :
    ∑ A ∈ traces T r C, ((lifts T C A).card - 1) = ports T C := by
  have h : ∑ A ∈ traces T r C, ((lifts T C A).card - 1 + 1) = (spanClusters T r C).card := by
    rw [← span_lift_count T hr]
    exact Finset.sum_congr rfl fun A ha => Nat.sub_add_cancel (lifts_nonempty ha).card_pos
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
  have := card_traces T hr hc
  have := ports_span T r C
  omega

theorem ports_budget {F : Finpartition (Finset.univ : Finset X)}
    (hsep : ∀ A ∈ F.parts, ∀ B ∈ F.parts, A ≠ B → Separates T A B) :
    (∑ C ∈ F.parts, ports T C) + 2 ≤ 2 * F.parts.card := by
  obtain ⟨r⟩ := nonempty_taxa T
  have h₁ := span_cluster_budget T r (P := F.parts) (fun _ h => F.nonempty_of_mem_parts h)
    (fun z => F.exists_mem (Finset.mem_univ z)) hsep
  have h₂ := Finset.sum_congr (s₁ := F.parts) rfl (fun C _ => ports_span T r C)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F.sum_card_parts, Finset.card_univ,
    Finset.sum_const, smul_eq_mul] at h₂
  omega

/- The combined multiplicity on one edge in the restricted tree. -/
noncomputable def marks (T T' : UnrootedBinaryTree X) (C A : Finset X) : ℕ :=
  ((lifts T C A).card - 1) + ((lifts T' C A).card - 1)

theorem marks_sum (hag : PairsAgree T T' C) (hr : r ∈ C) (hc : 1 < C.card) :
    ∑ A ∈ traces T r C, marks T T' C A = ports T C + ports T' C := by
  unfold marks
  rw [Finset.sum_add_distrib, ports_sum T hr hc, hag.traces_eq hr, ports_sum T' hr hc]

theorem combined_ports_budget {F : Finpartition (Finset.univ : Finset X)}
    (hf : IsAgreementForest T T' F) :
    (∑ C ∈ F.parts, (ports T C + ports T' C)) + 4 ≤ 4 * F.parts.card := by
  rw [isAgreementForest_iff] at hf
  have h := ports_budget (F := F) (T := T) (fun A ha B hb hne => (hf.2 A ha B hb hne).1)
  have h' := ports_budget (F := F) (T := T') (fun A ha B hb hne => (hf.2 A ha B hb hne).2)
  rw [Finset.sum_add_distrib]
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
