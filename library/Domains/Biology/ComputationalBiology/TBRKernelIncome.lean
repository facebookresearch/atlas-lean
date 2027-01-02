/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCharge
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Counting with the credit of each orientation

A singly marked pendant edge, read from the attachment towards the rest of the component,
is paid for from its exposed side. A fee of four plus that credit covers the edge, since
the reverse orientation can support fewer taxa when the credit is low.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C D E S : Finset X} {x : X} {P : Finset (Finset X)}

theorem marked_end (hx : x ∈ C) (hd : HighLift T C {x} D) (he : HighLift T' C {x} E)
    (hm : marks T T' C {x} = 1) :
    (∃ S ∈ edgeSplits T, x ∉ S ∧ D = insert x S ∧ E = {x}) ∨
    (∃ S ∈ edgeSplits T', x ∉ S ∧ E = insert x S ∧ D = {x}) := by
  have key : ∀ {U : UnrootedBinaryTree X} {A : Finset X}, HighLift U C {x} A →
      (lifts U C {x}).card = 2 → ∃ S ∈ edgeSplits U, x ∉ S ∧ A = insert x S := by
    intro U A ha h₂
    have hxA := ha.2 _ (singleton_lift U hx) (Finset.mem_singleton_self x)
    have hn : (A.erase x).Nonempty := by
      by_contra he
      have hs : A ⊆ {x} := by
        intro z hz
        exact Finset.mem_singleton.mpr (by_contra fun hh => he ⟨z, Finset.mem_erase.mpr ⟨hh, hz⟩⟩)
      have hle : (lifts U C {x}).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        have eq : ∀ V ∈ lifts U C {x}, V = {x} := by
          intro V hv
          refine Finset.Subset.antisymm ((ha.2 _ hv).trans hs) ?_
          exact (mem_lifts.mp hv).2 ▸ Finset.inter_subset_left
        exact fun B hb F hf => (eq B hb).trans (eq F hf).symm
      omega
    exact ⟨_, short_leaf_lift hx ha.1 h₂.le hn ⟨x, Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩,
      Finset.notMem_erase _ _, (Finset.insert_erase hxA).symm⟩
  unfold marks at hm
  have hp := (Finset.card_pos.mpr ⟨D, hd.1⟩)
  have hq := (Finset.card_pos.mpr ⟨E, he.1⟩)
  by_cases h : (lifts T C {x}).card = 2
  · obtain ⟨S, hs, hxs, hD⟩ := key hd h
    exact Or.inl ⟨S, hs, hxs, hD,
      Finset.card_le_one.mp (by omega) _ he.1 _ (singleton_lift _ hx)⟩
  · obtain ⟨S, hs, hxs, hE⟩ := key he (by omega)
    exact Or.inr ⟨S, hs, hxs, hE,
      Finset.card_le_one.mp (by omega) _ hd.1 _ (singleton_lift _ hx)⟩

theorem noChain_flip (hn : NoChain T T') : NoChain T' T :=
  fun a b c d L L' h' h => hn a b c d L' L h h'

theorem root_rate (hX : 3 < Fintype.card X) (hg : NoGuard T' T) (hs : S ∈ edgeSplits T)
    (hx : x ∉ S) {n} (h : Run T T' (insert x S)ᶜ {x}ᶜ n) (hn : NoChain T T') :
    n ≤ credit T T' S := by
  have ext := Run.step x h (by simp) (by simp) (by
    have he : insert x (insert x S)ᶜ = Sᶜ := (flip_step hx).symm
    rw [he]
    exact fun _ _ => compl_mem_edgeSplits hs) (by
      have he : insert x ({x} : Finset X)ᶜ = Finset.univ := by ext; simp
      simp [he, ChainCond])
  have hle := ext.le_three hn
  match n with
  | 0 => omega
  | 1 => exact credit_root_pos hX hg h hx (compl_compl _) (compl_compl _)
  | m + 2 =>
    have := credit_root_two hX hg h hx hs (compl_compl _) (compl_compl _)
    omega

theorem income_fees (hX : 3 < Fintype.card X) (hc : 2 < C.card)
    (hs : ∀ A ∈ P, A ≠ C → Separates T C A) (hs' : ∀ A ∈ P, A ≠ C → Separates T' C A)
    (hg : NoGuard T' T) (hg' : NoGuard T T') (hn : NoChain T T') :
    Fees T T' C 4 (fun x => income T T' P x + income T' T P x) := by
  refine ⟨by decide, fun _ _ _ => by omega, ?_, ?_⟩
  · intro x hx D E hd he hm
    rcases marked_end hx hd he hm with ⟨S, hS, hxS, rfl, rfl⟩ | ⟨S, hS, hxS, rfl, rfl⟩
    · obtain ⟨h₁, h₂⟩ := leaf_payer hc hx hxS hS hd.1 hs
      have hle := income_ge T' h₁ h₂
      exact ⟨_, credit_extends hX hg hn hS hxS (mem_lifts.mp hd.1).1, by omega⟩
    · obtain ⟨h₁, h₂⟩ := leaf_payer hc hx hxS hS he.1 hs'
      have hle := income_ge T h₁ h₂
      exact ⟨_, (credit_extends hX hg' (noChain_flip hn) hS hxS (mem_lifts.mp he.1).1).flip,
        by omega⟩
  · intro x hx D E hd he hm n h
    rcases marked_end hx hd he hm with ⟨S, hS, hxS, rfl, rfl⟩ | ⟨S, hS, hxS, rfl, rfl⟩
    · obtain ⟨h₁, h₂⟩ := leaf_payer hc hx hxS hS hd.1 hs
      have hle := (root_rate hX hg hS hxS h hn).trans (income_ge T' h₁ h₂)
      omega
    · obtain ⟨h₁, h₂⟩ := leaf_payer hc hx hxS hS he.1 hs'
      have hle := (root_rate hX hg' hS hxS h.flip (noChain_flip hn)).trans (income_ge T h₁ h₂)
      omega

theorem pair_of_one_port {y : X} (hn : 3 < Fintype.card X) (hxy : x ≠ y) (hp : ports T {x, y} = 1) :
    {x, y} ∈ edgeSplits T := by
  have hx : x ∈ ({x, y} : Finset X) := by simp
  have hy : y ∈ ({x, y} : Finset X) := by simp
  have hl : {x}ᶜ ∈ lifts T {x, y} {y} := by
    refine mem_lifts.mpr ⟨compl_mem_edgeSplits (singleton_mem_edgeSplits T x), ?_⟩
    ext z
    by_cases hz : z = x <;> simp [hz, hxy]
  have hmem : {y} ∈ traces T x {x, y} := by
    have h := (traces_binary (T := T) hx (by rw [Finset.card_pair hxy]; omega)).1
    simpa [Finset.erase_insert (show x ∉ ({y} : Finset X) by simp [hxy])] using h
  have sub : lifts T {x, y} {y} ⊆ spanClusters T x {x, y} := fun _ h => lift_in_span hx hmem h
  have hpos := ports_span T x {x, y}
  rw [Finset.card_pair hxy] at hpos
  have hcond := (short_leaf_lift hy hl ((Finset.card_le_card sub).trans (by omega))).flip
  have he : (({x} : Finset X)ᶜ.erase y)ᶜ = {x, y} := by ext z; simp; tauto
  rw [he] at hcond
  exact split_of_small hn hcond (by simp) (Finset.card_le_two.trans (by decide))

structure BasicReduced (T T' : UnrootedBinaryTree X) : Prop where
  cherry : NoCherry T T'
  chain : NoChain T T'
  guard : NoGuard T T'
  guard' : NoGuard T' T
  pendant : NoPendant T T'
  pendant' : NoPendant T' T

theorem component_income_bound (hX : 3 < Fintype.card X) (hc : C.Nonempty)
    (hag : PairsAgree T T' C) (hn : BasicReduced T T')
    (hs : ∀ A ∈ P, A ≠ C → Separates T C A) (hs' : ∀ A ∈ P, A ≠ C → Separates T' C A) :
    C.card + 9 ≤ 4 * (ports T C + ports T' C) +
      ∑ x ∈ C, (income T T' P x + income T' T P x) := by
  by_cases h : 2 < C.card
  · exact charge_component_fees (income_fees hX h hs hs' hn.guard' hn.guard hn.chain)
      h hag hn.cherry hn.chain
  by_cases h₂ : C.card = 2
  · have h₁ := ports_pair_pos T (by omega) h₂
    have h₁' := ports_pair_pos T' (by omega) h₂
    by_cases hpp : ports T C = 1 ∧ ports T' C = 1
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h₂
      exact (hn.cherry x y hxy (pair_of_one_port hX hxy hpp.1)
        (pair_of_one_port hX hxy hpp.2)).elim
    · omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by have := hc.card_pos; omega)
  have h₁ := singleton_income hn.pendant' hs
  have h₂ := singleton_income hn.pendant hs'
  rw [ports_singleton, ports_singleton, Finset.sum_singleton, Finset.card_singleton]
  omega

theorem income_linear_bound (hX : 3 < Fintype.card X) (hn : BasicReduced T T') :
    Fintype.card X + 9 ≤ 11 * mafNumber T T' := by
  obtain ⟨F, hf, he⟩ := optimal T T'
  have hp := combined_ports_budget hf
  rw [isAgreementForest_iff] at hf
  have ho := outside_budget (T := T) (F := F) (fun A ha B hb hne => (hf.2 A ha B hb hne).1)
  have ho' := outside_budget (T := T') (F := F) (fun A ha B hb hne => (hf.2 A ha B hb hne).2)
  have hi := income_budget T T' F.parts
  have hi' := income_budget T' T F.parts
  have hsum := Finset.sum_le_sum (s := F.parts) (fun A ha => component_income_bound hX
    (F.nonempty_of_mem_parts ha) (quartetsAgree_iff_pairsAgree.mp (hf.1 A ha)) hn
    (P := F.parts) (fun B hb hne => (hf.2 A ha B hb hne.symm).1)
      (fun B hb hne => (hf.2 A ha B hb hne.symm).2))
  have htotal : (∑ A ∈ F.parts, ∑ x ∈ A, (income T T' F.parts x + income T' T F.parts x)) =
      (∑ x, income T T' F.parts x) + ∑ x, income T' T F.parts x := by
    have hpart : ∀ f : X → ℕ, (∑ A ∈ F.parts, ∑ x ∈ A, f x) = ∑ x, f x := by
      intro f
      have := Finset.sum_biUnion (f := f) F.supIndep.pairwiseDisjoint
      rw [F.biUnion_parts] at this
      exact this.symm
    rw [← Finset.sum_add_distrib]
    exact hpart _
  rw [Finset.sum_add_distrib, F.sum_card_parts, Finset.card_univ, Finset.sum_const, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, htotal] at hsum
  rw [Finset.sum_add_distrib] at hsum hp
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
