/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelTerminal
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The base charge of three per attachment

The total number of edges outside the spans and the number of attachment points satisfy
an exact identity. This gives a leaf bound with main term nine times the distance and
an excess term depending only on the payments at the two ends of those edges.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C D E S : Finset X} {x a b c : X} {P : Finset (Finset X)}

theorem demand_two (h : PairGate T' T S a b) : 2 ≤ demand T T' S := by
  have hex : ∃ a b, PairGate T' T S a b := ⟨a, b, h⟩
  unfold demand
  split_ifs <;> decide

theorem demand_three (h : Barrier T' T S a b c) : 3 ≤ demand T T' S := by
  have hh : Heavy T T' S := ⟨_, _, _, h⟩
  have hne : Sᶜ.card ≠ 1 := by
    have hba : b ≠ a := fun he => h.nb (by simp [he])
    have hsub : ({b, a} : Finset X) ⊆ Sᶜ := by
      have hb : b ∉ S := fun he => h.nb (Finset.mem_insert_of_mem he)
      simp [Finset.insert_subset_iff, hb, h.na]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hba] at hle
    omega
  simp [demand, hh, hne]

theorem demand_extends (hX : 3 < Fintype.card X) (hn : NoChain T T')
    (hs : S ∈ edgeSplits T) (hx : x ∉ S) (h₁ : insert x S ∈ edgeSplits T) :
    Extends T T' (insert x S) {x} (4 - demand T T' S) := by
  have hr : Run T T' (insert x S) {x} 1 := Run.step x
    (Run.nil (D := S) (D' := ∅) (T := T) (T' := T') (fun _ _ => hs) (by simp [ChainCond]))
    hx (by simp) (fun _ _ => h₁) (fun _ _ => singleton_mem_edgeSplits T' x)
  have hp := demand_pos T T' S
  refine ⟨by omega, fun y hy hy' h₂ h₂' => ?_⟩
  have hb := split_of_small hX h₂' (by simp) (Finset.card_le_two.trans (by decide))
  have hp₂ := demand_two (show PairGate T' T S x y from
    ⟨hx, hy, by rwa [Finset.pair_comm], hs, h₁, h₂⟩)
  refine ⟨by omega, fun z hz hz' h₃ h₃' => ?_⟩
  have hc := split_of_small hX h₃' (by simp) Finset.card_le_three
  have hp₃ := demand_three (show Barrier T' T S x y z from
    ⟨hx, hy, hz, hb, hc, hs, h₁, h₂.mem (Finset.mem_insert_self _ _) hz, h₃⟩)
  exact ⟨by omega, ((hr.extends hn (by decide)).2 y hy hy' h₂ h₂' |>.2 z hz hz' h₃ h₃').2⟩

theorem demand_root (hX : 3 < Fintype.card X) (hn : NoChain T T') (hs : S ∈ edgeSplits T)
    (hx : x ∉ S) {n} (h : Run T T' (insert x S)ᶜ {x}ᶜ n) : n + 1 ≤ demand T T' S := by
  have hu := Run.step x h (by simp) (by simp) (by
    rw [← flip_step hx]
    exact fun _ _ => compl_mem_edgeSplits hs) (by
      have he : insert x ({x} : Finset X)ᶜ = Finset.univ := by ext; simp
      simp [he, ChainCond])
  have hm := hu.le_three hn
  generalize hD : (insert x S)ᶜ = D at h
  generalize hE : ({x} : Finset X)ᶜ = E at h
  have hd : Dᶜ = insert x S := by rw [← hD, compl_compl]
  have he : Eᶜ = {x} := by rw [← hE, compl_compl]
  cases h with
  | nil => exact demand_pos _ _ _
  | @step A B m y h hy hy' k₁ _ =>
    have ha := (flip_step hy).trans (congrArg (insert y) hd)
    have hb := (flip_step hy').trans (congrArg (insert y) he)
    have hxy : y ∉ insert x S := by rw [← hd]; simp
    have h₁ := k₁.flip
    rw [hd] at h₁
    have h₂ := h.conds.1.flip
    have h₂' := h.conds.2.flip
    rw [ha] at h₂
    rw [hb] at h₂'
    have hp := split_of_small hX h₂' (by simp) (Finset.card_le_two.trans (by decide))
    have h₁' := h₁.mem (Finset.mem_insert_self _ _) hxy
    cases h with
    | nil => exact demand_two (show PairGate T' T S x y from
        ⟨hx, hxy, by rwa [Finset.pair_comm], hs, h₁', h₂⟩)
    | @step F G _ z h hz hz' _ _ =>
      have hf := (flip_step hz).trans (congrArg (insert z) ha)
      have hG := (flip_step hz').trans (congrArg (insert z) hb)
      have hz₀ : z ∉ insert y (insert x S) := by rw [← ha]; simp
      have h₃ := h.conds.1.flip
      have h₃' := h.conds.2.flip
      rw [hf] at h₃
      rw [hG] at h₃'
      have he' := demand_three (show Barrier T' T S x y z from
        ⟨hx, hxy, hz₀, hp, split_of_small hX h₃' (by simp) Finset.card_le_three,
          hs, h₁', h₂.mem (Finset.mem_insert_self _ _) hz₀, h₃⟩)
      omega

theorem terminal_fees (hX : 3 < Fintype.card X) (hc : 2 < C.card)
    (hs : ∀ A ∈ P, A ≠ C → Separates T C A) (hs' : ∀ A ∈ P, A ≠ C → Separates T' C A)
    (hn : NoChain T T') : Fees T T' C 3 (fun x => payment T T' P x + payment T' T P x) := by
  classical
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro x hx hm
    have := twice_payment hc hx hm hs hs'
    omega
  · intro x hx D E hd he hm
    rcases marked_end hx hd he hm with ⟨S, hS, hxS, rfl, rfl⟩ | ⟨S, hS, hxS, rfl, rfl⟩
    · have hle := payment_ge T' (show S ∈ payers T P x from Finset.mem_filter.mpr
        (leaf_payer hc hx hxS hS hd.1 hs))
      exact ⟨_, demand_extends hX hn hS hxS (mem_lifts.mp hd.1).1, by omega⟩
    · have hle := payment_ge T (show S ∈ payers T' P x from Finset.mem_filter.mpr
        (leaf_payer hc hx hxS hS he.1 hs'))
      exact ⟨_, (demand_extends hX (noChain_flip hn) hS hxS (mem_lifts.mp he.1).1).flip,
        by omega⟩
  · intro x hx D E hd he hm n h
    rcases marked_end hx hd he hm with ⟨S, hS, hxS, rfl, rfl⟩ | ⟨S, hS, hxS, rfl, rfl⟩
    · have hle := payment_ge T' (show S ∈ payers T P x from Finset.mem_filter.mpr
        (leaf_payer hc hx hxS hS hd.1 hs))
      have := demand_root hX hn hS hxS h
      omega
    · have hle := payment_ge T (show S ∈ payers T' P x from Finset.mem_filter.mpr
        (leaf_payer hc hx hxS hS he.1 hs'))
      have := demand_root hX (noChain_flip hn) hS hxS h.flip
      omega

theorem component_demand_bound (hX : 3 < Fintype.card X) (hc : C.Nonempty)
    (hag : PairsAgree T T' C) (hn : NoCherry T T') (hch : NoChain T T')
    (hs : ∀ A ∈ P, A ≠ C → Separates T C A) (hs' : ∀ A ∈ P, A ≠ C → Separates T' C A) :
    C.card + 9 ≤ 3 * (ports T C + ports T' C) +
      ∑ x ∈ C, (payment T T' P x + payment T' T P x) := by
  by_cases h : 2 < C.card
  · exact charge_component_fees (terminal_fees hX h hs hs' hch) h hag hn hch
  by_cases h₂ : C.card = 2
  · have h₁ := ports_pair_pos T (by omega) h₂
    have h₁' := ports_pair_pos T' (by omega) h₂
    rw [Finset.sum_add_distrib]
    by_cases ht : 2 ≤ ports T C
    · have := pair_payment T' h₂ ht hs; omega
    by_cases ht' : 2 ≤ ports T' C
    · have := pair_payment T h₂ ht' hs'; omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h₂
    exact (hn x y hxy (pair_of_one_port hX hxy (by omega))
      (pair_of_one_port hX hxy (by omega))).elim
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by have := hc.card_pos; omega)
  have h₁ := singleton_payment T' hs
  have h₂ := singleton_payment T hs'
  rw [ports_singleton, ports_singleton, Finset.sum_singleton, Finset.card_singleton]
  omega

noncomputable def cost (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) (S : Finset X) :=
  if S ∈ Finset.univ.biUnion (payers T P) then demand T T' S else 0

theorem cost_sum (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) :
    (∑ S ∈ outside T P, cost T T' P S) = ∑ x, payment T T' P x := by
  classical
  have hdis : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint (payers T P) := by
    intro x hx y hy hne
    refine Finset.disjoint_left.mpr fun S h₁ h₂ => ?_
    obtain ⟨hs, hx'⟩ := Finset.mem_filter.mp h₁
    exact hne (CanPay.unique (mem_outside.mp hs).1 hx' (Finset.mem_filter.mp h₂).2)
  have he : (outside T P).filter (· ∈ Finset.univ.biUnion (payers T P)) =
      Finset.univ.biUnion (payers T P) := by
    ext S
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨_, _, hs⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hs).1
  unfold cost payment
  rw [← Finset.sum_filter, he, Finset.sum_biUnion hdis]

noncomputable def bill (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) :=
  ∑ S ∈ outside T P, (cost T T' P S + cost T T' P Sᶜ)

theorem bill_eq (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) :
    bill T T' P = 2 * ∑ x, payment T T' P x := by
  have he : ∑ S ∈ outside T P, cost T T' P Sᶜ = ∑ S ∈ outside T P, cost T T' P S := by
    refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) (fun _ h => outside_compl h)
      (fun _ h => outside_compl h) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
      (fun _ _ => rfl)
  rw [bill, Finset.sum_add_distrib, he, cost_sum, two_mul]

theorem bound_with_bill {F : Finpartition (Finset.univ : Finset X)} (hX : 3 < Fintype.card X)
    (hn : NoCherry T T') (hch : NoChain T T') (hf : IsAgreementForest T T' F)
    (he : F.parts.card = mafNumber T T' + 1) :
    2 * (Fintype.card X + 9) + 3 * ((outside T F.parts).card + (outside T' F.parts).card) ≤
      18 * mafNumber T T' + bill T T' F.parts + bill T' T F.parts := by
  rw [isAgreementForest_iff] at hf
  have ho := outside_budget (T := T) (F := F) (fun A ha B hb hne => (hf.2 A ha B hb hne).1)
  have ho' := outside_budget (T := T') (F := F) (fun A ha B hb hne => (hf.2 A ha B hb hne).2)
  have hsum := Finset.sum_le_sum (s := F.parts) (fun A ha => component_demand_bound hX
    (F.nonempty_of_mem_parts ha) (quartetsAgree_iff_pairsAgree.mp (hf.1 A ha)) hn hch
    (P := F.parts) (fun B hb hne => (hf.2 A ha B hb hne.symm).1)
      (fun B hb hne => (hf.2 A ha B hb hne.symm).2))
  have hpart : ∀ f : X → ℕ, (∑ A ∈ F.parts, ∑ x ∈ A, f x) = ∑ x, f x := by
    intro f
    have := Finset.sum_biUnion (f := f) F.supIndep.pairwiseDisjoint
    rw [F.biUnion_parts] at this
    exact this.symm
  rw [Finset.sum_add_distrib, F.sum_card_parts, Finset.card_univ, Finset.sum_const, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hpart, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hsum
  rw [bill_eq, bill_eq]
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
