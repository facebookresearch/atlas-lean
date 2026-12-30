/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRate
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Assigning an outside edge to its incident parts

An orientation belongs to the first part reached if there is no intermediate split
between the part and the edge. Separated parts cannot own the same orientation.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S D E C A B : Finset X} {r x : X} {P : Finset (Finset X)}

structure Owns (T : UnrootedBinaryTree X) (C S : Finset X) : Prop where
  edge : S ∈ edgeSplits T
  nonempty : C.Nonempty
  inside : C ⊆ Sᶜ
  minimal : ∀ D ∈ edgeSplits T, C ⊆ D → D ⊆ Sᶜ → D = Sᶜ

open Classical in
noncomputable def owned (T : UnrootedBinaryTree X) (C : Finset X) : Finset (Finset X) :=
  (edgeSplits T).filter (Owns T C)

theorem mem_owned : S ∈ owned T C ↔ Owns T C S := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨h.edge, h⟩⟩

theorem Owns.left (h : Owns T C S) (hd : D ∈ edgeSplits T) (hi : C ⊆ D)
    (hb : x ∈ Sᶜ) (hx : x ∉ D) : S ⊆ D := by
  obtain ⟨c, hc⟩ := h.nonempty
  intro y hy
  by_contra hn
  have hsub : D ⊆ Sᶜ := by
    intro z hz
    exact Finset.mem_compl.mpr fun hs => not_four hd h.edge hz hs (hi hc)
      (Finset.mem_compl.mp (h.inside hc)) hn hy hx (Finset.mem_compl.mp hb)
  exact hx ((h.minimal D hd hi hsub).symm ▸ hb)

theorem Owns.unique (h : Owns T C S) (h' : Owns T B S) (hs : Separates T C B) : False := by
  obtain ⟨D, hd, hi, ho⟩ := hs
  obtain ⟨b, hb⟩ := h'.nonempty
  obtain ⟨c, hc⟩ := h.nonempty
  obtain ⟨z, hz⟩ := nonempty_of_mem_edgeSplits h.edge
  have h₁ := h.left hd hi (h'.inside hb) (Finset.mem_compl.mp (ho hb)) hz
  have h₂ := h'.left (compl_mem_edgeSplits hd) ho (h.inside hc)
    (fun he => Finset.mem_compl.mp he (hi hc)) hz
  exact Finset.mem_compl.mp h₂ h₁

theorem Owns.outside (h : Owns T C S) (hp : ∀ B ∈ P, B ≠ C → Separates T C B) :
    S ∈ Kernel.outside T P := by
  refine mem_outside.mpr ⟨h.edge, ?_⟩
  rintro B hb ⟨⟨z, hz⟩, hs⟩
  rw [Finset.mem_inter] at hz
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp hs
  have hne : B ≠ C := fun he => Finset.mem_compl.mp (h.inside (he ▸ hz.1)) hz.2
  obtain ⟨D, hd, hi, ho⟩ := hp B hb hne
  exact Finset.mem_compl.mp (ho hz.1) (h.left hd hi (Finset.mem_compl.mpr hy')
    (Finset.mem_compl.mp (ho hy)) hz.2)

theorem owns_singleton (T : UnrootedBinaryTree X) (x : X) : Owns T {x} {x}ᶜ := by
  refine ⟨compl_mem_edgeSplits (singleton_mem_edgeSplits T x), by simp, by simp, ?_⟩
  intro D _ h₁ h₂
  exact Finset.Subset.antisymm h₂ (by simpa using h₁)

theorem owns_of_lifts (ha : A.Nonempty) (hr : r ∈ C) (hra : r ∉ A)
    (hd : D ∈ lifts T C A) (he : E ∈ lifts T C A) (hde : D ⊆ E)
    (hs : E \ D ∈ edgeSplits T) : Owns T C (E \ D) := by
  obtain ⟨hd, hd'⟩ := mem_lifts.mp hd
  obtain ⟨he, he'⟩ := mem_lifts.mp he
  obtain ⟨a, hA⟩ := ha
  have haD : a ∈ D ∩ C := hd'.symm ▸ hA
  rw [Finset.mem_inter] at haD
  have hrE : r ∉ E := fun h => hra (he' ▸ Finset.mem_inter.mpr ⟨h, hr⟩)
  have hrD : r ∉ D := fun he => hrE (hde he)
  have hse : C ⊆ (E \ D)ᶜ := by
    intro z hz
    refine Finset.mem_compl.mpr fun h => ?_
    obtain ⟨hzE, hzD⟩ := Finset.mem_sdiff.mp h
    have hzA : z ∈ A := he' ▸ Finset.mem_inter.mpr ⟨hzE, hz⟩
    exact hzD (Finset.mem_inter.mp (hd'.symm ▸ hzA : z ∈ D ∩ C)).1
  refine ⟨hs, ⟨r, hr⟩, hse, ?_⟩
  intro F hf hi ho
  obtain ⟨z, hz⟩ := nonempty_of_mem_edgeSplits hs
  have hzF : z ∉ F := fun h => Finset.mem_compl.mp (ho h) hz
  rw [Finset.mem_sdiff] at hz
  refine Finset.Subset.antisymm ho fun y hy => ?_
  by_cases hyE : y ∈ E
  · have hyD : y ∈ D := by_contra fun h => Finset.mem_compl.mp hy (Finset.mem_sdiff.mpr ⟨hyE, h⟩)
    exact by_contra fun hn => not_four hd hf haD.1 (hi haD.2) hyD hn hrD (hi hr) hz.2 hzF
  · exact by_contra fun hn => not_four he hf (hde haD.1) (hi haD.2) hz.1 hzF hrE (hi hr) hyE hn

noncomputable def receipts (T T' : UnrootedBinaryTree X) (C : Finset X) :=
  ∑ S ∈ owned T C, rate T T' S

theorem receipts_total (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (hs : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Separates T A B) :
    ∑ C ∈ P, receipts T T' C ≤ 3 * (outside T P).card := by
  classical
  have hd : (P : Set (Finset X)).PairwiseDisjoint (owned T) := by
    intro A ha B hb hne
    refine Finset.disjoint_left.mpr fun S h₁ h₂ => ?_
    exact (mem_owned.mp h₁).unique (mem_owned.mp h₂) (hs A ha B hb hne)
  have hsub : P.biUnion (owned T) ⊆ outside T P := by
    intro S hS
    obtain ⟨C, hc, h⟩ := Finset.mem_biUnion.mp hS
    exact (mem_owned.mp h).outside (fun B hb he => hs C hc B hb he.symm)
  have he : ∑ S ∈ outside T P, rate T T' Sᶜ = ∑ S ∈ outside T P, rate T T' S := by
    refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) (fun _ h => outside_compl h)
      (fun _ h => outside_compl h) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
      (fun _ _ => rfl)
  have hsum := Finset.sum_congr (s₁ := outside T P) rfl (fun S _ => rate_pair (by omega) hn S)
  rw [Finset.sum_add_distrib, he, Finset.sum_const, smul_eq_mul] at hsum
  unfold receipts
  rw [← Finset.sum_biUnion hd]
  exact (Finset.sum_le_sum_of_subset hsub).trans (by omega)

def Balanced (T T' : UnrootedBinaryTree X) (C : Finset X) : Prop :=
  2 * (C.card + 9) ≤ 6 * (ports T C + ports T' C) + receipts T T' C + receipts T' T C

theorem balanced_singleton (hX : 5 < Fintype.card X) (hn : Reduced T T') (x : X) :
    Balanced T T' {x} := by
  have aux : ∀ (U V : UnrootedBinaryTree X), singleRate U V x ≤ receipts U V {x} := by
    intro U V
    rw [← rate_at_singleton]
    exact Finset.single_le_sum (f := rate U V) (fun _ _ => Nat.zero_le _)
      (mem_owned.mpr (owns_singleton U x))
  have := hn.singleRate_sum hX x
  have := aux T T'
  have := aux T' T
  rw [Balanced, ports_singleton, ports_singleton, Finset.card_singleton]
  omega

theorem balanced_bound (hX : 5 < Fintype.card X) (hn : Reduced T T')
    {F : Finpartition (Finset.univ : Finset X)} (hf : IsAgreementForest T T' F)
    (he : F.parts.card = mafNumber T T' + 1)
    (hc : ∀ C ∈ F.parts, 1 < C.card → Balanced T T' C) :
    Fintype.card X + 9 ≤ 9 * mafNumber T T' := by
  rw [isAgreementForest_iff] at hf
  have h₁ := receipts_total hX hn.toBasicReduced (P := F.parts)
    (fun A ha B hb e => (hf.2 A ha B hb e).1)
  have h₂ := receipts_total hX hn.toBasicReduced.flip (P := F.parts)
    (fun A ha B hb e => (hf.2 A ha B hb e).2)
  have h₃ := outside_budget (F := F) (T := T) (fun A ha B hb e => (hf.2 A ha B hb e).1)
  have h₄ := outside_budget (F := F) (T := T') (fun A ha B hb e => (hf.2 A ha B hb e).2)
  have hb : ∀ C ∈ F.parts, Balanced T T' C := by
    intro C hC
    by_cases h : 1 < C.card
    · exact hc C hC h
    have := (F.nonempty_of_mem_parts hC).card_pos
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    exact balanced_singleton hX hn x
  unfold Balanced at hb
  have hsum := Finset.sum_le_sum hb
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, F.sum_card_parts, Finset.card_univ,
    Finset.sum_const, smul_eq_mul] at hsum
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
