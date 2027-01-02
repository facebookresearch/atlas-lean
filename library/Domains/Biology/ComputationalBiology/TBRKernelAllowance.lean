/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelOwned
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Assigning receipts to edges of a restricted tree

For one trace, take the intervening side between two consecutive lifts. The same side
cannot occur on another trace: both traces point away from the same root. Hence the
sum of the budgets of all traces is bounded by the receipts of the component.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S D E C A B L H : Finset X} {r x : X}

def Attached (T : UnrootedBinaryTree X) (C A S : Finset X) : Prop :=
  ∃ D ∈ lifts T C A, Disjoint D S ∧ D ∪ S ∈ lifts T C A

open Classical in
noncomputable def attached (T : UnrootedBinaryTree X) (C A : Finset X) :=
  (owned T C).filter (Attached T C A)

theorem mem_attached : S ∈ attached T C A ↔ Owns T C S ∧ Attached T C A S := by
  classical
  simp only [attached, Finset.mem_filter, mem_owned]

theorem attached_of_lifts (hr : r ∈ C) (ha : A ∈ traces T r C) (hd : D ∈ lifts T C A)
    (he : E ∈ lifts T C A) (hde : D ⊆ E) (hs : E \ D ∈ edgeSplits T) :
    E \ D ∈ attached T C A := by
  obtain ⟨hn, _, hnr, _⟩ := (mem_traces hr).mp ha
  exact mem_attached.mpr ⟨owns_of_lifts hn hr hnr hd he hde hs, D, hd,
    Finset.sdiff_disjoint.symm, by rwa [Finset.union_sdiff_of_subset hde]⟩

theorem attached_mono (hr : r ∈ C) (ha : A ∈ traces T r C) (hb : B ∈ traces T r C)
    (hs : S ∈ attached T C A) (ht : S ∈ attached T C B) : A ⊆ B := by
  obtain ⟨ho, D, hd, hds, hd'⟩ := mem_attached.mp hs
  obtain ⟨_, E, he, hes, he'⟩ := mem_attached.mp ht
  obtain ⟨hd, heq⟩ := mem_lifts.mp hd
  obtain ⟨he, heq'⟩ := mem_lifts.mp he
  obtain ⟨hd', hD⟩ := mem_lifts.mp hd'
  obtain ⟨he', hE⟩ := mem_lifts.mp he'
  have hrD : r ∉ D ∪ S := fun h => ((mem_traces hr).mp ha).2.2.1 (hD ▸ Finset.mem_inter.mpr ⟨h, hr⟩)
  have hrE : r ∉ E ∪ S := fun h => ((mem_traces hr).mp hb).2.2.1 (hE ▸ Finset.mem_inter.mpr ⟨h, hr⟩)
  obtain ⟨s, hs⟩ := nonempty_of_mem_edgeSplits ho.edge
  obtain ⟨y, hy⟩ := ((mem_traces hr).mp hb).1
  have hyE : y ∈ E := (Finset.mem_inter.mp (heq'.symm ▸ hy : y ∈ E ∩ C)).1
  intro z hz
  have hzD : z ∈ D ∩ C := heq.symm ▸ hz
  rw [Finset.mem_inter] at hzD
  have hzE : z ∈ E ∪ S := by
    by_contra h
    have hm := split_include (T := T) (P := D ∪ S) (Q := E ∪ S) (fun _ _ => hd')
      (fun _ _ => he') (Finset.mem_union_right _ hs) (Finset.mem_union_right _ hs)
      (Finset.mem_union_left _ hzD.1) h hrD hrE
    have hdy := (Finset.mem_union.mp (hm (Finset.mem_union_left _ hyE))).resolve_right
      (Finset.disjoint_left.mp hes hyE)
    exact not_four hd he' hdy (Finset.mem_union_left _ hyE) hzD.1 h
      (Finset.disjoint_right.mp hds hs) (Finset.mem_union_right _ hs)
      (fun h => hrD (Finset.mem_union_left _ h)) hrE
  exact hE ▸ Finset.mem_inter.mpr ⟨hzE, hzD.2⟩

noncomputable def allowance (T T' : UnrootedBinaryTree X) (C A : Finset X) : ℕ :=
  ∑ S ∈ attached T C A, rate T T' S

theorem allowance_total (T T' : UnrootedBinaryTree X) (hr : r ∈ C) :
    ∑ A ∈ traces T r C, allowance T T' C A ≤ receipts T T' C := by
  classical
  have hd : ((traces T r C) : Set (Finset X)).PairwiseDisjoint (attached T C) := by
    intro A ha B hb hne
    refine Finset.disjoint_left.mpr fun S hs ht => hne ?_
    exact Finset.Subset.antisymm (attached_mono hr ha hb hs ht) (attached_mono hr hb ha ht hs)
  have hsub : (traces T r C).biUnion (attached T C) ⊆ owned T C := by
    intro S hs
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hs
    exact mem_owned.mpr (mem_attached.mp h).1
  unfold allowance receipts
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset hsub

theorem allowance_ge (T' : UnrootedBinaryTree X) (hs : S ∈ attached T C A) :
    rate T T' S ≤ allowance T T' C A :=
  Finset.single_le_sum (f := rate T T') (fun _ _ => Nat.zero_le _) hs

theorem attached_compl (hs : S ∈ attached T C A) : S ∈ attached T C (C \ A) := by
  obtain ⟨ho, D, hd, hds, he⟩ := mem_attached.mp hs
  have hsub : A ⊆ C := (mem_lifts.mp hd).2 ▸ Finset.inter_subset_right
  have heq : (D ∪ S)ᶜ ∪ S = Dᶜ := by
    ext z
    by_cases hz : z ∈ S
    · simp [hz, Finset.disjoint_right.mp hds hz]
    · simp [hz]
  exact mem_attached.mpr ⟨ho, _, (complement_lift hsub).mp he,
    Finset.disjoint_left.mpr fun _ hm hm' => Finset.mem_compl.mp hm (Finset.mem_union_right _ hm'),
    heq.symm ▸ (complement_lift hsub).mp hd⟩

theorem allowance_compl (T T' : UnrootedBinaryTree X) (h : A ⊆ C) :
    allowance T T' C (C \ A) = allowance T T' C A := by
  have he : attached T C (C \ A) = attached T C A := by
    ext S
    refine ⟨fun hs => ?_, attached_compl⟩
    have hh := attached_compl hs
    rwa [Finset.sdiff_sdiff_eq_self h] at hh
  unfold allowance
  rw [he]

noncomputable def edgeBudget (T T' : UnrootedBinaryTree X) (C A : Finset X) : ℕ :=
  6 * marks T T' C A + allowance T T' C A + allowance T' T C A

theorem edgeBudget_total (hr : r ∈ C) (hc : 1 < C.card) (hag : PairsAgree T T' C) :
    ∑ A ∈ traces T r C, edgeBudget T T' C A ≤
      6 * (ports T C + ports T' C) + receipts T T' C + receipts T' T C := by
  unfold edgeBudget
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, marks_sum hag hr hc]
  have hh := allowance_total T' T hr
  rw [← hag.traces_eq hr] at hh
  exact Nat.add_le_add (Nat.add_le_add_left (allowance_total T T' hr) _) hh

theorem edgeBudget_compl (T T' : UnrootedBinaryTree X) (h : A ⊆ C) :
    edgeBudget T T' C (C \ A) = edgeBudget T T' C A := by
  unfold edgeBudget marks
  rw [card_complement_lifts T h, card_complement_lifts T' h,
    allowance_compl T T' h, allowance_compl T' T h]

theorem edgeBudget_mark (T T' : UnrootedBinaryTree X) (C A : Finset X) :
    6 * marks T T' C A ≤ edgeBudget T T' C A := by unfold edgeBudget; omega

theorem edgeBudget_ge (T' : UnrootedBinaryTree X) (hs : S ∈ attached T C A) :
    6 * marks T T' C A + rate T T' S ≤ edgeBudget T T' C A := by
  unfold edgeBudget
  have := allowance_ge T' hs
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
