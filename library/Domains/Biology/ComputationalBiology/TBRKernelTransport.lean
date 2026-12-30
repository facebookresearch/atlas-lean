/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelBalanceTriples
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Transporting a potential through a sequence of lifts

The lifts of a restricted edge form an inclusion chain. At each proper step we pass
another attachment and gain its allowance and six half-units. We only need an upper
bound, so the argument does not require a choice of enumeration of the attachments.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A D E U V S : Finset X} {r : X}

/- A proper subcluster lies on one side of any binary decomposition. -/
theorem split_child_contains (hd : D ∈ edgeSplits T) (he : E ∈ edgeSplits T) (hde : D ⊂ E)
    (hu : U ∈ edgeSplits T) (hv : V ∈ edgeSplits T) (h : U ∪ V = E) :
    D ⊆ U ∨ D ⊆ V := by
  obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits he
  by_contra! hn
  obtain ⟨u, huD, huV⟩ := Finset.not_subset.mp hn.2
  obtain ⟨v, hvD, hvU⟩ := Finset.not_subset.mp hn.1
  have huU := (Finset.mem_union.mp (h.symm ▸ hde.1 huD : u ∈ U ∪ V)).resolve_right huV
  have hvV := (Finset.mem_union.mp (h.symm ▸ hde.1 hvD : v ∈ U ∪ V)).resolve_left hvU
  have hzD : z ∉ D := fun hm => Finset.mem_compl.mp hz (hde.1 hm)
  have hzU : z ∉ U := fun hm => Finset.mem_compl.mp hz (h ▸ Finset.mem_union_left _ hm)
  have hzV : z ∉ V := fun hm => Finset.mem_compl.mp hz (h ▸ Finset.mem_union_right _ hm)
  have h₁ := split_include (T := T) (fun _ _ => hd) (fun _ _ => hu) huD huU hvD hvU hzD hzU
  have h₂ := split_include (T := T) (fun _ _ => hd) (fun _ _ => hv) hvD hvV huD huV hzD hzV
  exact hde.2 (h ▸ Finset.union_subset h₁ h₂)

theorem preceding_lift (hd : D ∈ lifts T C A) (he : E ∈ lifts T C A) (hde : D ⊂ E) :
    ∃ U ∈ lifts T C A, D ⊆ U ∧ U ⊂ E ∧ E \ U ∈ edgeSplits T := by
  have hd' := (mem_lifts.mp hd).1
  have he' := (mem_lifts.mp he).1
  have hcard := Finset.card_lt_card hde
  have hn := (nonempty_of_mem_edgeSplits hd').card_pos
  obtain ⟨L, hL, R, hR, hlr, hu⟩ := split_children he' (by omega)
  have step : ∀ {U V : Finset X}, U ∈ edgeSplits T → V ∈ edgeSplits T →
      Disjoint U V → U ∪ V = E → D ⊆ U →
      ∃ W ∈ lifts T C A, D ⊆ W ∧ W ⊂ E ∧ E \ W ∈ edgeSplits T := by
    intro U V hU hV hh hUV hi
    have hsub : U ⊆ E := hUV ▸ Finset.subset_union_left
    have h₁ := (mem_lifts.mp hd).2
    have h₂ := (mem_lifts.mp he).2
    have hm : U ∈ lifts T C A := mem_lifts.mpr ⟨hU, Finset.Subset.antisymm
      ((Finset.inter_subset_inter hsub le_rfl).trans h₂.le)
      (h₁.ge.trans (Finset.inter_subset_inter hi le_rfl))⟩
    obtain ⟨y, hy⟩ := nonempty_of_mem_edgeSplits hV
    have hyE : y ∈ E := hUV ▸ Finset.mem_union_right _ hy
    have hsd : E \ U = V := by
      rw [← hUV]
      ext x
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun hx => ⟨.inr hx, Finset.disjoint_right.mp hh hx⟩⟩
    exact ⟨U, hm, hi, ⟨hsub, fun h => Finset.disjoint_right.mp hh hy (h hyE)⟩, hsd.symm ▸ hV⟩
  rcases split_child_contains hd' he' hde hL hR hu with hi | hi
  · exact step hL hR hlr hu hi
  · exact step hR hL hlr.symm ((Finset.union_comm R L).trans hu) hi

noncomputable def partCharge (T T' : UnrootedBinaryTree X) (C A D : Finset X) : ℕ :=
  6 * ((lifts T C A).filter (· ⊂ D)).card +
    ∑ S ∈ (attached T C A).filter (· ⊆ D), rate T T' S

theorem partCharge_step (T' : UnrootedBinaryTree X) (hr : r ∈ C) (ha : A ∈ traces T r C)
    (hd : D ∈ lifts T C A) (he : E ∈ lifts T C A) (hde : D ⊂ E)
    (hs : E \ D ∈ edgeSplits T) :
    partCharge T T' C A D + 6 + rate T T' (E \ D) ≤ partCharge T T' C A E := by
  have hi : (lifts T C A).filter (· ⊂ D) ⊂ (lifts T C A).filter (· ⊂ E) := by
    refine ⟨?_, fun hh => ?_⟩
    · intro W hw
      obtain ⟨hw, ht⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw, ht.trans hde⟩
    · have := (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hd, hde⟩))).2
      exact this.2 le_rfl
  have hcard := Finset.card_lt_card hi
  have hinc : insert (E \ D) ((attached T C A).filter (· ⊆ D)) ⊆
      (attached T C A).filter (· ⊆ E) := by
    refine Finset.insert_subset (Finset.mem_filter.mpr
      ⟨attached_of_lifts hr ha hd he hde.1 hs, Finset.sdiff_subset⟩) ?_
    intro W hw
    obtain ⟨hw, ht⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, ht.trans hde.1⟩
  have hout : E \ D ∉ (attached T C A).filter (· ⊆ D) := by
    obtain ⟨y, hy⟩ := nonempty_of_mem_edgeSplits hs
    exact fun hh => (Finset.mem_sdiff.mp hy).2 ((Finset.mem_filter.mp hh).2 hy)
  have hsum := Finset.sum_le_sum_of_subset (f := rate T T') hinc
  rw [Finset.sum_insert hout] at hsum
  unfold partCharge
  omega

theorem partCharge_le (T' : UnrootedBinaryTree X) (hd : D ∈ lifts T C A) :
    partCharge T T' C A D ≤ 6 * ((lifts T C A).card - 1) + allowance T T' C A := by
  have hsub : (lifts T C A).filter (· ⊂ D) ⊆ (lifts T C A).erase D := by
    intro W hw
    obtain ⟨hw, ht⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨(Finset.ssubset_iff_subset_ne.mp ht).2, hw⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hd] at hcard
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hcard)
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

theorem transport_lifts (T' : UnrootedBinaryTree X) (hr : r ∈ C) (ha : A ∈ traces T r C)
    (q : Finset X → ℤ) (hstep : ∀ D ∈ lifts T C A, ∀ E ∈ lifts T C A, D ⊂ E →
      E \ D ∈ edgeSplits T → q E ≤ q D + 6 + rate T T' (E \ D))
    (hd : D ∈ lifts T C A) (he : E ∈ lifts T C A) (hde : D ⊆ E) :
    q E ≤ q D + 6 * (((lifts T C A).card - 1 : ℕ) : ℤ) + allowance T T' C A := by
  suffices q E ≤ q D + partCharge T T' C A E by have := partCharge_le T' he; omega
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases heq : D = E
    · rw [heq]; omega
    obtain ⟨U, hu, hdu, hue, hs⟩ := preceding_lift hd he
      (Finset.ssubset_iff_subset_ne.mpr ⟨hde, heq⟩)
    have := ih U hue hu hdu
    have := partCharge_step T' hr ha hu he hue hs
    have := hstep U hu E he hue hs
    omega

end WantedExt.Biology.TBRKernelWanted.Kernel
