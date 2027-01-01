/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPocketTest
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Facing singleton breaks

If two singleton breaks face each other, their remaining split has three leaves
on each inward side and admits no further common leaf in either direction. A leaf
on the outward side would be a third route leaf, alongside the two short ends.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N : Finset X} {x d a b y z w : X}

structure Stump (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop where
  left : D.card = 3
  right : E.card = 3
  inside : ∀ u, ¬ Tip T T' D E u
  outside : ∀ u, ¬ Tip T T' Dᶜ Eᶜ u

theorem Stump.flip (h : Stump T T' D E) : Stump T' T E D :=
  ⟨h.right,h.left,fun u t => h.inside u ⟨t.2.1,t.1,t.2.2.2,t.2.2.1⟩,
    fun u t => h.outside u ⟨t.2.1,t.1,t.2.2.2,t.2.2.1⟩⟩

theorem Stump.zero (h : Stump T T' D E) (ha : Aligned T T' D E) (hn : BasicReduced T T') :
    value T T' D E = 0 := by
  have hi : Strip T T' D E D E 0 := .base (fun _ _ => ha.left) (fun _ _ => ha.right) h.inside
  have ho : Strip T T' Dᶜ Eᶜ Dᶜ Eᶜ 0 := .base (fun _ _ => ha.compl.left)
    (fun _ _ => ha.compl.right) h.outside
  have h₁ := value_no_run hn ha hi
  have h₂ := value_no_run hn ha.compl ho
  rw [value_reverse] at h₂
  omega

theorem Junction.facing_out (h : Junction T T' {d} {d,x} {y,z} {y} V N)
    (h₁ : SingleFront T T' x d a b) (hyz : y ≠ z) (hn : Tight T T')
    (hX : 5 < Fintype.card X) (ht : Tip T T' V N w) : False := by
  have hdy := Finset.disjoint_singleton_left.mp h.left.du
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdy
  have hxy := Finset.disjoint_singleton_right.mp h.right.du
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxy
  have hna : a ∉ ({y} : Finset X) := by
    intro ha
    have hb := h₁.coherent hX h.right h.first.right h.second.right ha
    exact h₁.pair.ab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
  obtain ⟨ha,hb⟩ := h₁.on_other hX h hna
  have he : Nᶜ = ({y,d,x} : Finset X) := by
    ext t; rw [h.right.mem,Finset.mem_singleton,or_comm]; simp
  have hx : x ∉ N := Finset.disjoint_left.mp h.right.dv (by simp)
  have hy : y ∉ N := Finset.disjoint_left.mp h.right.uv (by simp)
  have hd : d ∉ V := Finset.disjoint_left.mp h.left.dv (by simp)
  have hy' : y ∉ V := Finset.disjoint_left.mp h.left.uv (by simp)
  have hz : z ∉ V := Finset.disjoint_left.mp h.left.uv (by simp)
  have hw := ht.1
  have hw' := ht.2.1
  have hdw : d ≠ w := fun e => hd (e.symm ▸ hw)
  have hyw : y ≠ w := fun e => hy' (e.symm ▸ hw)
  have hzw : z ≠ w := fun e => hz (e.symm ▸ hw)
  have hsize : 2 < N.card := by
    have hh : Nᶜ.card ≤ 3 := he ▸ Finset.card_le_three
    rw [Finset.card_compl] at hh; omega
  have hwa : w ∉ ({a,b} : Finset X) := by
    intro hmem
    have heq := end_of_split ht.2.2.2 (fun _ _ => h₁.pair.pair)
      (by rw [Finset.insert_erase hw']; simp [Finset.insert_subset_iff,ha,hb])
      (Finset.notMem_erase w N) hmem (by rwa [Finset.insert_erase hw'] : x ∉ insert w (N.erase w))
      (by rw [Finset.card_pair h₁.pair.ab]; decide)
    rw [Finset.insert_erase hw'] at heq
    exact hsize.not_ge (by rw [heq]; exact Finset.card_le_two)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hwa
  have hr : OnRoute T' x a b w := OnRoute.of_tail ht.2.2.2
    (by rw [Finset.insert_erase hw']; exact fun _ _ => h.second.right)
    (Finset.notMem_erase w N) (by rwa [Finset.insert_erase hw'] : x ∉ insert w (N.erase w))
    (Finset.mem_erase.mpr ⟨Ne.symm hwa.1,ha⟩) (Finset.mem_erase.mpr ⟨Ne.symm hwa.2,hb⟩)
  have hry : OnRoute T' x a b y := by
    refine ⟨{d,x}, h₁.cherry, by rw [← he]; exact h.second.compl.right,
      by simp [hxy], by simp, by rw [← he]; simp [ha], by rw [← he]; simp [hb]⟩
  refine hn.route x a b {d,y,w} {z} (V.erase w) ⟨h₁.pair, .inl (by simp [hdy.1,hdw,hyw]),
    ?_, fun _ _ => singleton_mem_edgeSplits T z, ht.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro t hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    exacts [h₁.route,hry,hr]
  · simp [Ne.symm hdy.2,hyz.symm,hzw]
  · simp [hd,hy']
  · simp [hz]
  · intro t hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hh : t ∈ ({d} : Finset X)ᶜ := by simp [hm.1]
    rw [← h.left.union,Finset.mem_union,Finset.mem_insert] at hh
    exact hh.imp (fun he => he.resolve_left hm.2.1) (fun hv => Finset.mem_erase.mpr ⟨hm.2.2,hv⟩)

theorem Junction.facing (h : Junction T T' D E U M V N) (hn : Tight T T')
    (hX : 5 < Fintype.card X) (h₁ : SingleArm T T' D E) (h₂ : SingleArm T' T M U) :
    Stump T T' Vᶜ Nᶜ := by
  obtain ⟨d,x,a,b,rfl,rfl,hf⟩ := h₁
  obtain ⟨y,z,p,q,rfl,rfl,hg⟩ := h₂
  have hd := Finset.disjoint_singleton_left.mp h.left.du
  have hy := Finset.disjoint_singleton_right.mp h.right.du
  have hdx : d ≠ x := fun he => hf.other (by simp [he])
  have hyz : y ≠ z := fun he => hg.other (by simp [he])
  have hV : Vᶜ = ({d,y,z} : Finset X) := by ext t; rw [h.left.mem]; simp
  have hN : Nᶜ = ({y,d,x} : Finset X) := by
    ext t; rw [h.right.mem,Finset.mem_singleton,or_comm]; simp
  have hvc : Vᶜ.card = 3 := by rw [hV, Finset.card_insert_of_notMem hd,Finset.card_pair hyz]
  have hnc : Nᶜ.card = 3 := by rw [hN, Finset.card_insert_of_notMem hy,Finset.card_pair hdx]
  refine ⟨hvc,hnc,?_,by rw [compl_compl,compl_compl]; exact fun _ => h.facing_out hf hyz hn hX⟩
  intro w ht
  have hw : w = d := by
    by_contra he
    have ht' := pair_of_tips h.second.compl.left ht.1 (by rw [hV]; simp : d ∈ Vᶜ) he ht.2.2.1
      (by rw [hV, Finset.erase_insert hd]; exact fun _ _ => hg.cherry)
    exact (show ¬ Vᶜ.card ≤ 2 by omega) (by rw [ht']; exact Finset.card_le_two)
  have hw' : w ≠ y := by subst w; exact fun he => hd (by simp [he])
  have ht' := pair_of_tips h.second.compl.right ht.2.1 (by rw [hN]; simp : y ∈ Nᶜ) hw' ht.2.2.2
    (by rw [hN, Finset.erase_insert hy]; exact fun _ _ => hf.cherry)
  exact (show ¬ Nᶜ.card ≤ 2 by omega) (by rw [ht']; exact Finset.card_le_two)

end WantedExt.Biology.TBRKernelWanted.Kernel
