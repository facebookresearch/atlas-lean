/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCredit
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Assigning credit to leaves

An oriented split not cutting any part can pay for the leaf immediately outside it.
When its complement has at least three taxa, this leaf is unique. The remaining type
of split used here pays for a singleton part.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D E S : Finset X} {x y : X} {P : Finset (Finset X)}

noncomputable def outside (T : UnrootedBinaryTree X) (P : Finset (Finset X)) :=
  edgeSplits T \ P.biUnion (spanSides T)

theorem mem_outside : S ∈ outside T P ↔ S ∈ edgeSplits T ∧ ∀ A ∈ P, ¬ Across S A := by
  simp only [outside, Finset.mem_sdiff, Finset.mem_biUnion, mem_spanSides]
  exact ⟨fun h => ⟨h.1, fun A ha he => h.2 ⟨A, ha, h.1, he⟩⟩,
    fun h => ⟨h.1, fun ⟨A, ha, _, he⟩ => h.2 A ha he⟩⟩

theorem outside_compl (hs : S ∈ outside T P) : Sᶜ ∈ outside T P := by
  rw [mem_outside] at hs ⊢
  exact ⟨compl_mem_edgeSplits hs.1, fun A ha h => hs.2 A ha (by simpa using h.compl)⟩

theorem edgeSplits_card (T : UnrootedBinaryTree X) : (edgeSplits T).card + 6 =
    4 * Fintype.card X := by
  obtain ⟨r⟩ := nonempty_taxa T
  have he : (edgeSplits T).filter (r ∉ ·) = clusterSet T r := by
    ext A
    rw [Finset.mem_filter]
    exact ⟨fun h => cluster_of_split h.1 h.2, fun h =>
      ⟨split_of_cluster h, notMem_of_mem_clusterSet _ _ h⟩⟩
  rw [card_halves r (fun _ h => compl_mem_edgeSplits h), he]
  have := card_clusters T r
  omega

theorem outside_budget {F : Finpartition (Finset.univ : Finset X)}
    (hsep : ∀ A ∈ F.parts, ∀ B ∈ F.parts, A ≠ B → Separates T A B) :
    (outside T F.parts).card + 2 * (∑ C ∈ F.parts, ports T C) + 6 = 6 * F.parts.card := by
  obtain ⟨r⟩ := nonempty_taxa T
  have hpair : (F.parts : Set (Finset X)).PairwiseDisjoint (spanSides T) := by
    intro A ha B hb hne
    refine Finset.disjoint_left.mpr fun D hd hd' => (hsep A ha B hb hne).not_across
      (mem_spanSides.mp hd).1 (mem_spanSides.mp hd).2 (mem_spanSides.mp hd').2
  have hsub : F.parts.biUnion (spanSides T) ⊆ edgeSplits T := by
    intro D hd
    obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hd
    exact (mem_spanSides.mp hm).1
  have ht := Finset.card_le_card hsub
  have hu : (outside T F.parts).card + (F.parts.biUnion (spanSides T)).card =
      (edgeSplits T).card := by rw [outside, Finset.card_sdiff_of_subset hsub]; omega
  rw [Finset.card_biUnion hpair] at hu
  have hsum := Finset.sum_congr (s₁ := F.parts) rfl (fun C _ => ports_span T r C)
  have hsum' := Finset.sum_congr (s₁ := F.parts) rfl (fun C _ => card_spanSides T r C)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F.sum_card_parts, Finset.card_univ,
    Finset.sum_const, smul_eq_mul] at hsum hsum'
  have := edgeSplits_card T
  omega

def CanPay (T : UnrootedBinaryTree X) (x : X) (S : Finset X) : Prop :=
  x ∉ S ∧ (Sᶜ = {x} ∨ (2 < Sᶜ.card ∧ insert x S ∈ edgeSplits T))

theorem CanPay.unique (hs : S ∈ edgeSplits T) (hx : CanPay T x S) (hy : CanPay T y S) :
    x = y := by
  by_contra hne
  obtain ⟨hx, hx' | ⟨hc, hx'⟩⟩ := hx
  · exact hne (Finset.mem_singleton.mp
      (hx' ▸ Finset.mem_compl.mpr hy.1 : y ∈ ({x} : Finset X))).symm
  obtain ⟨hy, hy' | ⟨-, hy'⟩⟩ := hy
  · rw [hy', Finset.card_singleton] at hc; omega
  obtain ⟨z, hz⟩ := nonempty_of_mem_edgeSplits hs
  have h : ¬ Sᶜ ⊆ {x, y} := fun h => hc.not_ge ((Finset.card_le_card h).trans Finset.card_le_two)
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl] at hw hw'
  exact not_four hx' hy' (s := w) (Finset.mem_insert_of_mem hz) (Finset.mem_insert_of_mem hz)
    (Finset.mem_insert_self _ _) (by simp [hx, hne]) (by simp [hy, Ne.symm hne])
    (Finset.mem_insert_self _ _) (by simp [hw, hw']) (by simp [hw, hw'])

open Classical in
noncomputable def payers (T : UnrootedBinaryTree X) (P : Finset (Finset X)) (x : X) :=
  (outside T P).filter (CanPay T x)

noncomputable def income (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) (x : X) :=
  ∑ S ∈ payers T P x, credit T T' S

open Classical in
theorem income_ge (T' : UnrootedBinaryTree X) (hs : S ∈ outside T P) (hx : CanPay T x S) :
    credit T T' S ≤ income T T' P x :=
  Finset.single_le_sum (f := credit T T') (fun _ _ => Nat.zero_le _)
    (show S ∈ payers T P x from Finset.mem_filter.mpr ⟨hs, hx⟩)

theorem income_budget (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) :
    ∑ x, income T T' P x ≤ (outside T P).card := by
  classical
  have hdis : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint (payers T P) := by
    intro x hx y hy hne
    refine Finset.disjoint_left.mpr fun S h₁ h₂ => ?_
    obtain ⟨hs, hx'⟩ := Finset.mem_filter.mp h₁
    exact hne (CanPay.unique (mem_outside.mp hs).1 hx' (Finset.mem_filter.mp h₂).2)
  have hsub : Finset.univ.biUnion (payers T P) ⊆ outside T P := by
    intro S hS
    obtain ⟨_, _, hs⟩ := Finset.mem_biUnion.mp hS
    exact (Finset.mem_filter.mp hs).1
  have he : ∑ S ∈ outside T P, credit T T' Sᶜ = ∑ S ∈ outside T P, credit T T' S := by
    refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) (fun _ h => outside_compl h)
      (fun _ h => outside_compl h) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
      (fun _ _ => rfl)
  have hbound := Finset.sum_le_sum (s := outside T P) (fun S _ => credit_pair T T' S)
  rw [Finset.sum_add_distrib, he, Finset.sum_const, smul_eq_mul] at hbound
  unfold income
  rw [← Finset.sum_biUnion hdis]
  exact (Finset.sum_le_sum_of_subset hsub).trans (by omega)

theorem leaf_payer_aux (hn : 1 < C.card) (hx : x ∈ C) (hxs : x ∉ S)
    (hs : S ∈ edgeSplits T) (hl : insert x S ∈ lifts T C {x})
    (hsep : ∀ A ∈ P, A ≠ C → Separates T C A) : S ∈ outside T P ∧ C ⊆ Sᶜ := by
  obtain ⟨hi, h⟩ := mem_lifts.mp hl
  have hsub : C ⊆ Sᶜ := by
    intro z hz
    refine Finset.mem_compl.mpr fun hz' => ?_
    have he : z ∈ ({x} : Finset X) := h ▸ Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hz', hz⟩
    exact hxs (Finset.mem_singleton.mp he ▸ hz')
  refine ⟨mem_outside.mpr ⟨hs, ?_⟩, hsub⟩
  rintro A ha ⟨⟨z, hz⟩, hnA⟩
  rw [Finset.mem_inter] at hz
  have hne : A ≠ C := fun he => Finset.mem_compl.mp (hsub (he ▸ hz.1)) hz.2
  have hsep' := hsep A ha hne
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp hnA
  have hxA : x ∉ A := by
    obtain ⟨D, -, hD, hD'⟩ := hsep'
    exact fun he => Finset.mem_compl.mp (hD' he) (hD hx)
  have hwx : w ≠ x := fun he => hxA (he ▸ hw)
  have hs' := between_part hsep' (P₀ := S) (Q₀ := insert x S) (fun _ _ => hs)
    (fun _ _ => hi) (Finset.subset_insert _ _)
    (fun _ hm hm' => (Finset.mem_insert.mp hm).resolve_right hm') hxs
    (Finset.mem_insert_self _ _) hx hz.1 hz.2 hw (by simp [hwx, hw'])
  have := Finset.card_le_card hs'
  rw [Finset.card_singleton] at this
  omega

theorem leaf_payer (hn : 2 < C.card) (hx : x ∈ C) (hxs : x ∉ S)
    (hs : S ∈ edgeSplits T) (hl : insert x S ∈ lifts T C {x})
    (hsep : ∀ A ∈ P, A ≠ C → Separates T C A) : S ∈ outside T P ∧ CanPay T x S := by
  obtain ⟨ho, hsub⟩ := leaf_payer_aux (by omega) hx hxs hs hl hsep
  exact ⟨ho, hxs, Or.inr ⟨hn.trans_le (Finset.card_le_card hsub), (mem_lifts.mp hl).1⟩⟩

theorem singleton_income (hp : NoPendant T' T)
    (hsep : ∀ A ∈ P, A ≠ {x} → Separates T {x} A) : 1 ≤ income T T' P x := by
  refine (credit_singleton hp x).trans (income_ge _ (mem_outside.mpr
    ⟨compl_mem_edgeSplits (singleton_mem_edgeSplits T x), ?_⟩) ⟨by simp, Or.inl (compl_compl _)⟩)
  rintro A ha ⟨⟨z, hz⟩, hn⟩
  rw [Finset.mem_inter, Finset.mem_compl] at hz
  have hne : A ≠ {x} := fun h => hz.2 (h ▸ hz.1)
  obtain ⟨D, _, h₁, h₂⟩ := hsep A ha hne
  exact hn fun _ he => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp (h₂ he) (h₁ h)

end WantedExt.Biology.TBRKernelWanted.Kernel
