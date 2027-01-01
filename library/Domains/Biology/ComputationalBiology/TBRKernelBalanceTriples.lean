/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelAllocation
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Components with only two attachments

In a component with three leaves, the three singleton traces, one read in reverse,
account for all ports. A unique port makes the component a split. With no common
cherry the two trees must then give the triple opposite orders, so both orientations
facing the component receive the full rate.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A : Finset X} {r x y z : X}

theorem triple_lifts (T : UnrootedBinaryTree X) (hc : C.card = 3) (hr : r ∈ C)
    (hxy : x ≠ y) (he : C.erase r = {x, y}) :
    (lifts T C {r}).card - 1 + ((lifts T C {x}).card - 1) +
      ((lifts T C {y}).card - 1) = ports T C := by
  have h₂ : 1 < C.card := by omega
  have hh := traces_binary (T := T) hr h₂
  have hx : x ∈ C.erase r := by simp [he]
  have hy : y ∈ C.erase r := by simp [he]
  have hs : traces T r C = {C.erase r, {x}, {y}} := by
    have hsub : ({C.erase r, {x}, {y}} : Finset (Finset X)) ⊆ traces T r C :=
      Finset.insert_subset hh.1 (Finset.insert_subset (hh.2.2.1 x hx)
        (Finset.singleton_subset_iff.mpr (hh.2.2.1 y hy)))
    have ht := card_traces T hr h₂
    have hd : C.erase r ∉ ({{x}, {y}} : Finset (Finset X)) := by
      have h₁ := Finset.card_erase_of_mem hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (e | e) <;> rw [e, Finset.card_singleton] at h₁ <;> omega
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem hd, Finset.card_pair (by simpa using hxy)]
    omega
  have hnot : C.erase r ∉ ({{x}, {y}} : Finset (Finset X)) := by
    have h₁ := Finset.card_erase_of_mem hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e) <;> rw [e, Finset.card_singleton] at h₁ <;> omega
  have hcomp : C \ C.erase r = {r} := by ext p; by_cases hp : p = r <;> simp [hp, hr]
  have h := ports_sum T hr h₂
  rw [hs, Finset.sum_insert hnot, Finset.sum_pair (by simpa using hxy),
    card_complement_lifts T (Finset.erase_subset _ _), hcomp] at h
  omega

theorem small_port_split (hX : 3 < Fintype.card X) (hc : C.card = 3)
    (hp : ports T C ≤ 1) : C ∈ edgeSplits T := by
  have aux : ∃ r ∈ C, ∃ x y, x ≠ y ∧ C.erase r = {x, y} ∧
      (lifts T C {x}).card ≤ 1 ∧ (lifts T C {y}).card ≤ 1 := by
    obtain ⟨a,b,c,hab,hac,hbc,h⟩ := Finset.card_eq_three.mp hc
    have ha : a ∈ C := by simp [h]
    have hb : b ∈ C := by simp [h]
    have hc' : c ∈ C := by simp [h]
    have ea : C.erase a = {b, c} := by rw [h, Finset.erase_insert (by simp [hab,hac])]
    have eb : C.erase b = {a, c} := by
      rw [h, Finset.insert_comm a b, Finset.erase_insert (by simp [hab.symm,hbc])]
    have ec : C.erase c = {a, b} := by
      rw [h, Finset.pair_comm b c, Finset.insert_comm a c,
        Finset.erase_insert (by simp [hac.symm,hbc.symm])]
    have := triple_lifts T hc ha hbc ea
    by_cases h₁ : 1 < (lifts T C {b}).card
    · exact ⟨b, hb, a, c, hac, eb, by omega, by omega⟩
    by_cases h₂ : 1 < (lifts T C {c}).card
    · exact ⟨c, hc', a, b, hab, ec, by omega, by omega⟩
    exact ⟨a, ha, b, c, hbc, ea, by omega, by omega⟩
  obtain ⟨r, hr, x, y, hxy, he, h₁, h₂⟩ := aux
  have hh := traces_binary (T := T) hr (show 1 < C.card by omega)
  have hx : x ∈ C.erase r := by simp [he]
  have hy : y ∈ C.erase r := by simp [he]
  have ht := triple_lifts T hc hr hxy he
  obtain ⟨D, hd⟩ := low_lift hr hh.1
  obtain ⟨U, V, hu, hv, -, h⟩ := split_low hr (by omega) hh.1 (hh.2.2.1 x hx)
    (hh.2.2.1 y hy) (by simp [hxy]) (by rw [he, Finset.singleton_union]) hd
  have eu := Finset.card_le_one.mp h₁ _ hu.1 _ (singleton_lift _ (Finset.mem_of_mem_erase hx))
  have ev := Finset.card_le_one.mp h₂ _ hv.1 _ (singleton_lift _ (Finset.mem_of_mem_erase hy))
  rw [eu, ev, Finset.singleton_union, ← he] at h
  subst D
  have ht' := (short_leaf_lift hr (root_high hr hd).1 (by omega)).flip
  have eq : ((C.erase r)ᶜ.erase r)ᶜ = C := by ext p; by_cases e : p = r <;> simp [e, hr]
  rw [eq] at ht'
  exact split_of_small hX ht' ⟨r, hr⟩ hc.le

theorem triple_positive (hX : 3 < Fintype.card X) (hc : C.card = 3)
    (T : UnrootedBinaryTree X) : 0 < ports T C := by
  by_contra! hp
  have hs := small_port_split hX hc (T := T) (by omega)
  obtain ⟨r, hr⟩ := nonempty_of_mem_edgeSplits hs
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp
    (show (C.erase r).card = 2 by rw [Finset.card_erase_of_mem hr, hc])
  have h₁ := triple_lifts T hc hr hxy he
  have haux : ∀ z ∈ C, (lifts T C {z}).card ≤ 1 := by
    intro z hz
    by_cases h : z = r
    · subst z; omega
    have hz' := Finset.mem_erase.mpr ⟨h, hz⟩
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl <;> omega
  obtain ⟨u, v, huv, ht, hsub⟩ := split_cherry hs (by omega)
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp (show ¬ C ⊆ {u,v} by
    intro h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    omega)
  have eq : insert w ({u,v} : Finset X) = C := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hw hsub)
    (by rw [Finset.card_insert_of_notMem hw', Finset.card_pair huv, hc])
  have hl : ({u,v} : Finset X)ᶜ ∈ lifts T C {w} := by
    refine mem_lifts.mpr ⟨compl_mem_edgeSplits ht, ?_⟩
    rw [← eq]
    ext p
    by_cases h : p = w
    · subst p
      exact iff_of_true (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hw', by simp⟩) (by simp)
    · simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, h]
      tauto
  have e := Finset.card_le_one.mp (haux w hw) _ hl _ (singleton_lift T hw)
  have := congrArg Finset.card e
  rw [Finset.card_compl, Finset.card_pair huv, Finset.card_singleton] at this
  omega

theorem shared_triple_rate (hc : C.card = 3) (h : C ∈ edgeSplits T) (h' : C ∈ edgeSplits T')
    (hn : BasicReduced T T') : 6 ≤ receipts T T' C := by
  obtain ⟨x, hx, hs, -⟩ := peel_leaf h' (pairsAgree_of_card_le_three hc.le)
    hn.cherry h le_rfl (by omega)
  obtain ⟨u, v, huv, ht, hsub⟩ := split_cherry h' (by omega)
  have he : x ∈ ({u, v} : Finset X) := by
    by_contra he
    have hinc : ({u, v} : Finset X) ⊆ C.erase x := fun z hz => Finset.mem_erase.mpr
      ⟨fun e => he (e ▸ hz), hsub hz⟩
    have heq := Finset.eq_of_subset_of_card_le hinc (by
      rw [Finset.card_erase_of_mem hx, hc, Finset.card_pair huv])
    exact hn.cherry u v huv (heq.symm ▸ hs) ht
  obtain ⟨y, hy, heq⟩ := exists_eq_pair_of_mem (Finset.card_pair huv) he
  rw [heq] at ht hsub
  have hyC := hsub (show y ∈ ({x, y} : Finset X) by simp)
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp (show ¬ C ⊆ {x, y} by
    intro he
    have := (Finset.card_le_card he).trans Finset.card_le_two
    omega)
  have hC : ({z, x, y} : Finset X) = C := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hz hsub)
    (by rw [Finset.card_insert_of_notMem hz', Finset.card_pair hy.symm, hc])
  have hxy : y ∉ insert x Cᶜ := by simp [hy, hyC]
  have hz₀ : z ∉ insert y (insert x Cᶜ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    simp [hz'.1, hz'.2, hz]
  have he₁ : insert x Cᶜ = (C.erase x)ᶜ := by ext; simp
  have he₂ : insert y (insert x Cᶜ) = ({z} : Finset X)ᶜ := by
    rw [← hC]
    ext w
    simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton] at hz' ⊢
    grind
  have hh : Heavy T T' Cᶜ := by
    refine ⟨x, y, z, by simpa using hx, hxy, hz₀, by rwa [Finset.pair_comm],
      by rwa [Finset.pair_comm y x, hC], compl_mem_edgeSplits h, ?_, ?_, ?_⟩
    · rw [he₁]; exact compl_mem_edgeSplits hs
    · rw [he₂]; exact compl_mem_edgeSplits (singleton_mem_edgeSplits T z)
    · rw [he₂]
      have he₃ : insert z ({z} : Finset X)ᶜ = Finset.univ := by ext; simp
      simp [he₃, ChainCond]
  have ho : Owns T C Cᶜ := by
    refine ⟨compl_mem_edgeSplits h, ⟨x, hx⟩, by simp, ?_⟩
    exact fun _ _ hi ho => Finset.Subset.antisymm ho (by simpa using hi)
  rw [← hh.rate_eq hn]
  exact Finset.single_le_sum (f := rate T T') (fun _ _ => Nat.zero_le _) (mem_owned.mpr ho)

theorem balanced_few_ports (hX : 3 < Fintype.card X) (hc : 2 < C.card)
    (hn : BasicReduced T T') (hag : PairsAgree T T' C) (hp : ports T C + ports T' C ≤ 2) :
    Balanced T T' C := by
  have hle := charge_component hc hag hn.cherry hn.chain
  have ht : C.card = 3 := by omega
  have := triple_positive hX ht T
  have := triple_positive hX ht T'
  have h₁ := small_port_split (T := T) hX ht (by omega)
  have h₂ := small_port_split (T := T') hX ht (by omega)
  have := shared_triple_rate ht h₁ h₂ hn
  have := shared_triple_rate ht h₂ h₁ hn.flip
  unfold Balanced
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
