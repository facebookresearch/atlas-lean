/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelAllowance
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The budget of a two-leaf component

With three ports in total, the leaves are a cherry in one tree. The other tree has a
pair of gates in opposite directions. Each gate receives at least three half-units.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S R A B C : Finset X} {x y : X}

theorem first_pair_side (hne : x ≠ y) (h : ports T {x, y} = 2) :
    ∃ S ∈ edgeSplits T, x ∉ S ∧ y ∉ S ∧ 2 < Sᶜ.card ∧ insert x S ∈ lifts T {x, y} {x} := by
  have hcard := pair_lifts T hne.symm
  rw [Finset.pair_comm y x, h] at hcard
  obtain ⟨S, hs, hx, hl, hh⟩ := first_lift (T := T) (C := {x, y}) (x := x)
    (by simp) (by rw [Finset.card_pair hne]; decide) (by omega)
  refine ⟨S, hs, hx, ?_, by omega, hl⟩
  intro hy
  have he : y ∈ ({x} : Finset X) := (mem_lifts.mp hl).2 ▸
    Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hy, by simp⟩
  exact hne (Finset.mem_singleton.mp he).symm

theorem pair_side_unique (hne : x ≠ y) (h : ports T {x, y} = 2)
    (ha : A ∈ lifts T {x, y} {x}) (hb : B ∈ lifts T {x, y} {x})
    (h₁ : 1 < A.card) (h₂ : 1 < Aᶜ.card) (h₃ : 1 < B.card) (h₄ : 1 < Bᶜ.card) : A = B := by
  have hx := singleton_lift T (show x ∈ ({x, y} : Finset X) by simp)
  have hy : {y}ᶜ ∈ lifts T {x, y} {x} := by
    refine mem_lifts.mpr ⟨compl_mem_edgeSplits (singleton_mem_edgeSplits T y), ?_⟩
    ext z
    by_cases hz : z = x <;> simp [hz, hne]
  have hcard := pair_lifts T hne.symm
  rw [Finset.pair_comm y x, h] at hcard
  have hxy : ({x} : Finset X) ≠ {y}ᶜ := by
    intro he
    have hu := Finset.card_le_univ A
    rw [Finset.card_compl] at h₂
    have ht := congrArg Finset.card he
    rw [Finset.card_singleton, Finset.card_compl, Finset.card_singleton] at ht
    omega
  let H := ((lifts T {x, y} {x}).erase {x}).erase {y}ᶜ
  have hc : H.card ≤ 1 := by
    rw [show H = ((lifts T {x, y} {x}).erase {x}).erase {y}ᶜ from rfl,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
      Finset.card_erase_of_mem hx, hcard]
  have hm : ∀ D ∈ lifts T {x, y} {x}, 1 < D.card → 1 < Dᶜ.card → D ∈ H := by
    intro D hd hl hr
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hd⟩⟩
    · rintro rfl
      simp at hr
    · rintro rfl
      simp at hl
  exact Finset.card_le_one.mp hc _ (hm _ ha h₁ h₂) _ (hm _ hb h₃ h₄)

theorem two_port_receipts (hn : BasicReduced T T') (hX : 3 < Fintype.card X)
    (hne : x ≠ y) (h : ports T {x, y} = 2) (hc : {x, y} ∈ edgeSplits T') :
    6 ≤ receipts T T' {x, y} := by
  obtain ⟨S, hs, hx, hy, hS, hL⟩ := first_pair_side hne h
  obtain ⟨R, hr, hy', hx', hR, hU⟩ := first_pair_side hne.symm (by rwa [Finset.pair_comm])
  rw [Finset.pair_comm y x] at hU
  have hU' : (insert y R)ᶜ ∈ lifts T {x, y} {x} := by
    have hh := (complement_lift (show ({y} : Finset X) ⊆ {x, y} by simp)).mp hU
    have he : ({x, y} : Finset X) \ {y} = {x} := by ext z; by_cases hz : z = x <;> simp [hz, hne]
    rwa [he] at hh
  have he : insert x S = (insert y R)ᶜ := by
    have hs' := (nonempty_of_mem_edgeSplits hs).card_pos
    have hr' := (nonempty_of_mem_edgeSplits hr).card_pos
    apply pair_side_unique hne h hL hU'
    · rw [Finset.card_insert_of_notMem hx]; omega
    · rw [Finset.card_compl] at hS ⊢
      rw [Finset.card_insert_of_notMem hx]; omega
    · rw [Finset.card_compl] at hR ⊢
      rw [Finset.card_insert_of_notMem hy']; omega
    · rw [compl_compl, Finset.card_insert_of_notMem hy']; omega
  have h₁ : PairGate T' T S x y := by
    refine ⟨hx, by simp [hy, hne.symm], hc, hs, (mem_lifts.mp hL).1, ?_⟩
    rw [he, ← flip_step hy']
    exact fun _ _ => compl_mem_edgeSplits hr
  have h₂ : PairGate T' T R y x := by
    refine ⟨hy', by simp [hx', hne], by rwa [Finset.pair_comm], hr, (mem_lifts.mp hU).1, ?_⟩
    have he' : insert y R = (insert x S)ᶜ := by rw [he, compl_compl]
    rw [he', ← flip_step hx]
    exact fun _ _ => compl_mem_edgeSplits hs
  have hS' : S ∈ owned T {x, y} := by
    have hh : insert x S \ ({x} : Finset X) = S := by ext z; by_cases hz : z = x <;> simp [hz, hx]
    have he' := owns_of_lifts (Finset.singleton_nonempty x) (show y ∈ ({x, y} : Finset X) by simp)
      (by simp [hne.symm]) (singleton_lift T (by simp)) hL (by simp) (by rwa [hh])
    exact mem_owned.mpr (hh ▸ he')
  have hR' : R ∈ owned T {x, y} := by
    have hh : insert y R \ ({y} : Finset X) = R := by ext z; by_cases hz : z = y <;> simp [hz, hy']
    have he' := owns_of_lifts (Finset.singleton_nonempty y) (show x ∈ ({x, y} : Finset X) by simp)
      (by simp [hne]) (singleton_lift T (by simp)) hU (by simp) (by rwa [hh])
    exact mem_owned.mpr (hh ▸ he')
  have hne' : S ≠ R := by
    obtain ⟨z, hz⟩ := nonempty_of_mem_edgeSplits hs
    intro hsr
    have hz' : z ∈ (insert y R)ᶜ := he ▸ Finset.mem_insert_of_mem hz
    exact Finset.mem_compl.mp hz' (Finset.mem_insert_of_mem (hsr ▸ hz))
  have hsub : ({S, R} : Finset (Finset X)) ⊆ owned T {x, y} := by
    simp [Finset.insert_subset_iff, hS', hR']
  have ht := Finset.sum_le_sum_of_subset (f := rate T T') hsub
  rw [Finset.sum_pair hne'] at ht
  have := h₁.payment hn hX
  have := h₂.payment hn hX
  unfold receipts
  omega

theorem balanced_two (hn : BasicReduced T T') (hX : 3 < Fintype.card X) (hc : C.card = 2) :
    Balanced T T' C := by
  obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hc
  have hp := ports_pair_pos T (by omega) hc
  have hp' := ports_pair_pos T' (by omega) hc
  unfold Balanced
  rw [hc]
  by_cases h : ports T {x, y} = 1
  · have hs := pair_of_one_port hX hne h
    have hn' : ports T' {x, y} ≠ 1 := fun he => hn.cherry x y hne hs (pair_of_one_port hX hne he)
    by_cases h₂ : ports T' {x, y} = 2
    · have := two_port_receipts hn.flip hX hne h₂ hs; omega
    · omega
  by_cases h' : ports T' {x, y} = 1
  · have hs := pair_of_one_port hX hne h'
    by_cases h₂ : ports T {x, y} = 2
    · have := two_port_receipts hn hX hne h₂ hs; omega
    · omega
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
