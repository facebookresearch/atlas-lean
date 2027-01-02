/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelMixedRoute

/-!
# The value at every mixed junction

Regroup the short leaf of the singleton break, the two near leaves of the pair and
the common tip of the last arm. The four leaves agree in either order of the pair.
The two exterior sides are the tail of the pair and the remainder of the last arm.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N K L R : Finset X} {x d a b v y z : X}

theorem Arms.remainders (h : Arms D (insert y (insert z L)) V) (hd : d ∈ D)
    (hD : D ⊆ {d,x}) (hv : v ∈ V) (hy : y ∉ insert z L) (hz : z ∉ L) :
    Disjoint L {y,z,d,v} ∧ Disjoint (V.erase v) {y,z,d,v} ∧ Disjoint L (V.erase v) ∧
    (∀ w, w ≠ x → w ∉ ({y,z,d,v} : Finset X) → w ∈ L ∨ w ∈ V.erase v) := by
  have hsub : L ⊆ insert y (insert z L) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hdl := Finset.disjoint_left.mp (h.du.mono_right hsub) hd
  have hvl := Finset.disjoint_right.mp (h.uv.mono_left hsub) hv
  have hyv : y ∉ V := Finset.disjoint_left.mp h.uv (by simp)
  have hzv : z ∉ V := Finset.disjoint_left.mp h.uv (by simp)
  have hdv := Finset.disjoint_left.mp h.dv hd
  have hyl : y ∉ L := fun hm => hy (Finset.mem_insert_of_mem hm)
  refine ⟨by simp [hyl,hz,hdl,hvl],by simp [hyv,hzv,hdv],
    h.uv.mono hsub (Finset.erase_subset _ _),?_⟩
  intro w hw hm
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
  have hwd : w ∈ Dᶜ := Finset.mem_compl.mpr fun h₀ => hw
    (Finset.mem_singleton.mp ((Finset.mem_insert.mp (hD h₀)).resolve_left hm.2.2.1))
  rw [← h.union,Finset.mem_union] at hwd
  exact hwd.imp (fun he => (Finset.mem_insert.mp ((Finset.mem_insert.mp he).resolve_left
    hm.1)).resolve_left hm.2.1) (fun he => Finset.mem_erase.mpr ⟨hm.2.2.2,he⟩)

theorem Junction.mixed_same (h : Junction T T' {d} {d,x} U M V N) (hn : NoRally T T')
    (hX : 9 < Fintype.card X) (hf : SingleFront T T' x d a b) (hp : PairArm T T' U M)
    (ht : Tip T T' V N v) : False := by
  obtain ⟨y,z,L,rfl,rfl,hy,hz,hl,hr⟩ := hp.path
  have hyz : y ≠ z := fun e => hy (by simp [e])
  obtain ⟨ha,hb,ho⟩ := h.mixed_route hn.toTight hX hf hr (.inl (Finset.card_pair hyz)) ht
  have hdx : d ≠ x := fun e => hf.other (by simp [e])
  have hx := Finset.disjoint_left.mp h.right.du (by simp : x ∈ ({d,x} : Finset X))
  have hdv : d ≠ v := fun he => Finset.disjoint_left.mp h.left.dv (by simp) (he.symm ▸ ht.1)
  have hxv : x ≠ v := fun he => Finset.disjoint_left.mp h.right.dv (by simp) (he.symm ▸ ht.2.1)
  have hvc := h.left.card
  rw [Finset.card_singleton, Finset.card_pair hyz] at hvc
  have he : {y,z,d,v} ∈ edgeSplits T := by
    have hh := h.left.terminal ht.1 ht.2.2.1 (by omega) (by simp)
    have heq : insert v ({d} ∪ {y,z} : Finset X) = {y,z,d,v} := by
      ext w
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
      tauto
    rwa [heq] at hh
  have hag := h.quartet (d := d) (y := y) (z := z) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) hyz ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.right.remainders (x := x) (d := d) (by simp) le_rfl ht.2.1 hy hz
  simp only [Finset.mem_insert,not_or] at hx
  refine hn.rally x d a b v {y,z,d,v} L (N.erase v) ⟨hf.routeEnd,hdv,ho,by simp,
    by simp [hx.1,hx.2.1,hdx.symm,hxv],hag,h₁,h₂,h₃,h₄,.inl ⟨hl,ht.2.2.2,he,
      Nᶜ,h.second.compl.right,?_,?_,?_,?_,?_⟩⟩
  · exact h.right.swap.swap.rotate.rotate.left (by simp)
  · simpa using Finset.mem_of_mem_erase ha
  · simpa using Finset.mem_of_mem_erase hb
  · exact ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans
      h.right.rotate.rotate.right
  · rw [compl_compl]; exact Finset.erase_subset _ _

theorem Junction.mixed_flip (h : Junction T T' {d} {d,x} U M V N) (hn : NoRally T T')
    (hX : 9 < Fintype.card X) (hf : SingleFront T T' x d a b) (hp : PairArm T' T M U)
    (ht : Tip T T' V N v) : False := by
  obtain ⟨y,z,L,rfl,rfl,hy,hz,hl,hr⟩ := hp.path
  have hyz : y ≠ z := fun e => hy (by simp [e])
  obtain ⟨ha,hb,ho⟩ := h.mixed_route hn.toTight hX hf hr.flip (.inr (Finset.card_pair hyz)) ht
  have hdx : d ≠ x := fun e => hf.other (by simp [e])
  have hx := Finset.disjoint_left.mp h.right.du (by simp : x ∈ ({d,x} : Finset X))
  have hdv : d ≠ v := fun he => Finset.disjoint_left.mp h.left.dv (by simp) (he.symm ▸ ht.1)
  have hxv : x ≠ v := fun he => Finset.disjoint_left.mp h.right.dv (by simp) (he.symm ▸ ht.2.1)
  have hnc := h.right.card
  rw [Finset.card_pair hdx,Finset.card_pair hyz] at hnc
  have heq : insert v ({d,x} ∪ {y,z} : Finset X) = insert x {y,z,d,v} := by
    ext w
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
    tauto
  have he := h.right.terminal ht.2.1 ht.2.2.2 (by omega) (by simp)
  rw [heq] at he
  have hag := h.quartet (d := d) (y := y) (z := z) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) hyz ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.left.remainders (x := x) (d := d) (by simp) (by simp) ht.1 hy hz
  have hd := Finset.disjoint_singleton_left.mp h.left.du
  have hy' := Finset.disjoint_right.mp h.right.uv ht.2.1
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hd hy'
  have ht' : insert x ({y,z,d,v} : Finset X) = (N.erase v)ᶜ := by
    rw [← heq]
    ext w
    rw [Finset.mem_insert, Finset.mem_union,← h.right.mem]
    simp
  refine hn.rally x d a b v {y,z,d,v} L (V.erase v) ⟨hf.routeEnd,hdv,ho,by simp,
    by simp [hx.1,hx.2,hdx.symm,hxv],hag,h₁,h₂,h₃,h₄,.inr ⟨hl,ht.2.2.1,he,
      by rw [ht',Finset.mem_compl,not_not]; exact ha,
      by rw [ht',Finset.mem_compl,not_not]; exact hb,y,by simp,Ne.symm hd.1,Ne.symm hy'.1⟩⟩

theorem mixed_of_no_rally (hn : NoRally T T') (hX : 9 < Fintype.card X) : Mixed T T' := by
  intro D E U M V N h hf hp
  obtain ⟨d,x,a,b,rfl,rfl,hf⟩ := hf
  have ho : ¬ Stump T T' V N := by
    intro hs
    have h₁ := h.left.card
    have h₂ := h.right.card
    have hdx : d ≠ x := fun e => hf.other (by simp [e])
    rw [Finset.card_singleton,hs.left] at h₁
    rw [Finset.card_pair hdx,hs.right] at h₂
    rcases hp with hp | hp <;> have := hp.size.1 <;> omega
  refine le_trans ?_ (adjusted_zero h.second hn.toBasicReduced ho)
  obtain ⟨A,B,n,hv⟩ := h.second.strip
  cases n with
  | zero => exact value_no_run hn.toBasicReduced h.second hv
  | succ n =>
    obtain ⟨v,ht⟩ := hv.tip
    exact (hp.elim (fun hh => h.mixed_same hn hX hf hh ht)
      (fun hh => h.mixed_flip hn hX hf hh ht)).elim

end WantedExt.Biology.TBRKernelWanted.Kernel
