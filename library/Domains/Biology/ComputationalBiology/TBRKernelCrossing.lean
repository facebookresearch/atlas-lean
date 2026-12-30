/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelWing
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A quartet across a single attachment

The two tips on each side give an agreeing quartet. In the tree where a pair
is pendant, the entire quartet is pendant after the attachment is removed.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D F G H L R M N K : Finset X} {x y z a b u v : X}

theorem Wing.split (h : Wing T D y z L) (g : Wing T G u v R) (hd : Disjoint D G) :
    Disjoint L {y,z,u,v} ∧ Disjoint R {y,z,u,v} ∧ Disjoint L R ∧
      (∀ w, w ∉ ({y,z,u,v} : Finset X) → w ∈ D ∨ w ∈ G → w ∈ L ∨ w ∈ R) := by
  have hy : y ∉ L := fun e => h.first (Finset.mem_insert_of_mem e)
  have hu : u ∉ R := fun e => g.first (Finset.mem_insert_of_mem e)
  have hd₁ := hd.mono_left h.sub
  have hd₂ := hd.mono_right g.sub
  refine ⟨by simp [hy,h.second,Finset.disjoint_right.mp hd₁ g.left,
    Finset.disjoint_right.mp hd₁ g.right],by simp [hu,g.second,Finset.disjoint_left.mp hd₂ h.left,
      Finset.disjoint_left.mp hd₂ h.right],hd.mono h.sub g.sub,?_⟩
  intro w hw he
  rw [h.eq,g.eq] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he hw
  tauto

theorem Wing.close (h : Wing T D y z L) (g : Wing T G u v R) (hd : D.card = 2)
    (hdis : Disjoint D G) (hcover : D ∪ G = Kᶜ) (hX : 5 < Fintype.card X) (hk : K.card ≤ 1) :
    {y,z,u,v} ∪ K ∈ edgeSplits T := by
  have h₀ : L = ∅ := Finset.card_eq_zero.mp (by have := h.size; omega)
  have he : ({y,z,u,v} : Finset X) ∪ K = Rᶜ := by
    ext w
    have ha : w ∈ D ∨ w ∈ G ↔ w ∉ K := by rw [← Finset.mem_union, hcover, Finset.mem_compl]
    have hw : w ∈ R → w ∉ K := fun e => ha.mp (.inr (g.sub e))
    have hw' := hdis.mono_right g.sub
    have hu : u ∉ R := fun e => g.first (Finset.mem_insert_of_mem e)
    have hy := Finset.disjoint_left.mp hw' h.left
    have hz := Finset.disjoint_left.mp hw' h.right
    rw [Finset.mem_union,Finset.mem_compl]
    constructor
    · rintro (hh | hh)
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl | rfl
        exacts [hy,hz,hu,g.second]
      · exact fun e => hw e hh
    · intro hr
      by_cases he : w ∈ K
      · exact .inr he
      have hh := ha.mpr he
      rw [h.eq,h₀,g.eq] at hh
      left
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty] at hh ⊢
      tauto
  have hc := congrArg Finset.card hcover
  rw [Finset.card_union_of_disjoint hdis, Finset.card_compl] at hc
  have := g.size
  rw [he]
  exact compl_mem_edgeSplits
    (g.far (Finset.card_pos.mp (by omega)) ⟨_, Finset.mem_compl.mpr g.second⟩)

theorem Wing.virtual (h : Wing T D y z L) (g : Wing T G u v R) (hd : Disjoint D G) :
    VirtualCherry T y z {z,u,v} D := by
  refine ⟨h.side,h.left,h.right,?_⟩
  intro w hw hm
  rcases Finset.mem_insert.mp hw with rfl | he
  · rfl
  · exact (Finset.disjoint_left.mp hd hm ((Finset.insert_subset g.left
      (Finset.singleton_subset_iff.mpr g.right)) he)).elim

theorem Wing.agreement (h : Wing T D y z L) (g : Wing T G u v R)
    (h' : Wing T' F y z M) (g' : Wing T' H u v N) (hd : Disjoint D G) (hd' : Disjoint F H) :
    PairsAgree T T' {y,z,u,v} := by
  have hy := Finset.disjoint_left.mp hd h.left
  have hyu : y ≠ u := fun e => hy (e.symm ▸ g.left)
  have hyv : y ≠ v := fun e => hy (e.symm ▸ g.right)
  exact (h.virtual g hd).agree (h'.virtual g' hd') (by simp) (by simp [h.ne,hyu,hyv])
    (pairsAgree_of_card_le_three Finset.card_le_three)

theorem Wing.close_either (h : Wing T D y z L) (g : Wing T G u v R)
    (hs : D.card = 2 ∨ G.card = 2) (hdis : Disjoint D G) (hcover : D ∪ G = Kᶜ)
    (hX : 5 < Fintype.card X) (hk : K.card ≤ 1) : {y,z,u,v} ∪ K ∈ edgeSplits T := by
  rcases hs with hs | hs
  · exact h.close g hs hdis hcover hX hk
  · have heq : ({y,z,u,v} : Finset X) = {u,v,y,z} := by
      ext w; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [heq]
    exact g.close h hs hdis.symm ((Finset.union_comm _ _).trans hcover) hX hk

structure Crossing (T T' : UnrootedBinaryTree X) (x y z u v : X)
    (D G F L R M N : Finset X) : Prop where
  bridge : Bridge T T' {x} D F G
  left : Wing T D y z L
  right : Wing T G u v R
  first : Wing T' F y z M
  second : Wing T' Fᶜ u v N
  short : (D.card = 2 ∨ G.card = 2) ∨ (F.card = 2 ∨ Fᶜ.card = 2)

theorem Crossing.swap (h : Crossing T T' x y z u v D G F L R M N) :
    Crossing T T' x u v y z G D Fᶜ R L N M := by
  refine ⟨h.bridge.swap,h.right,h.left,h.second,by simpa using h.first,?_⟩
  rw [compl_compl]
  exact h.short.imp Or.symm Or.symm

theorem Crossing.off (h : Crossing T T' x y z u v D G F L R M N) : x ∉ ({y,z,u,v} : Finset X) := by
  have hd := Finset.disjoint_singleton_left.mp h.bridge.arms.du
  have hg := Finset.disjoint_singleton_left.mp h.bridge.arms.dv
  intro hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [hd h.left.left,hd h.left.right,hg h.right.left,hg h.right.right]

theorem Crossing.rally (h : Crossing T T' x y z u v D G F L R M N)
    (hn : NoRally T T') (hX : 9 < Fintype.card X) (hp : EndPair T' T x a b)
    (ha : a ∈ L) (hb : b ∈ L) : False := by
  have hd := Finset.disjoint_singleton_left.mp h.bridge.arms.du
  have hdis := h.bridge.arms.uv
  have hdis' : Disjoint F Fᶜ := Finset.disjoint_left.mpr fun _ hw hm => Finset.mem_compl.mp hm hw
  obtain ⟨hr₁,hr₂⟩ := h.left.route hd ha hb
  have hag := (h.left.agreement h.right h.first h.second hdis hdis').symm
  rcases h.short with hs | hs
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h.first.split h.second hdis'
    have he := h.left.close_either h.right hs hdis h.bridge.arms.union (by omega) (by simp)
    rw [Finset.union_singleton] at he
    have hua := Finset.disjoint_right.mp hdis h.right.left
    have huy : u ≠ y := fun e => hua (e.symm ▸ h.left.left)
    have huz : u ≠ z := fun e => hua (e.symm ▸ h.left.right)
    refine hn.rally' x y a b z {y,z,u,v} M N ⟨⟨hp,hr₁⟩,h.left.ne,hr₂,by simp,h.off,hag,
      h₁,h₂,h₃,fun w _ hw => h₄ w hw (by rw [Finset.mem_compl]; exact em _),
      .inr ⟨h.first.far,h.second.far,he,
        ?_,?_,u,by simp,huy,huz⟩⟩
    · exact fun e => Finset.disjoint_left.mp (h.left.split h.right hdis).1 ha
        ((Finset.mem_insert.mp e).resolve_left hp.xa.symm)
    · exact fun e => Finset.disjoint_left.mp (h.left.split h.right hdis).1 hb
        ((Finset.mem_insert.mp e).resolve_left hp.xb.symm)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h.left.split h.right hdis
    have he := h.first.close_either h.second hs hdis' (K := ∅) (by simp) (by omega) (by simp)
    rw [Finset.union_empty] at he
    refine hn.rally' x y a b z {y,z,u,v} R L ⟨⟨hp,hr₁⟩,h.left.ne,hr₂,by simp,h.off,hag,
      h₂,h₁,h₃.symm,?_,.inl ⟨h.right.far,h.left.far,he,Dᶜ,h.bridge.first.compl.left,
        Finset.mem_compl.mpr hd,by simp [h.left.sub ha],by simp [h.left.sub hb],?_,?_⟩⟩
    · intro w hw hk
      exact (h₄ w hk (by rw [← Finset.mem_union,h.bridge.arms.union]; simp [hw])).symm
    · exact fun _ hm => Finset.mem_compl.mpr (Finset.disjoint_right.mp hdis (h.right.sub hm))
    · rw [compl_compl]; exact h.left.sub

theorem Crossing.elim (h : Crossing T T' x y z u v D G F L R M N)
    (hn : NoRally T T') (hX : 9 < Fintype.card X) (hp : EndPair T' T x a b)
    (hsize : (D.card = 2 ∧ 4 ≤ F.card) ∨ (F.card = 2 ∧ 4 ≤ D.card)) : False := by
  have hd := Finset.disjoint_singleton_left.mp h.bridge.arms.du
  have hg := Finset.disjoint_singleton_left.mp h.bridge.arms.dv
  have hh := h.bridge.arms.card
  rw [Finset.card_singleton] at hh
  have ht : a ∈ D ∨ a ∈ G := by
    rw [← Finset.mem_union,h.bridge.arms.union]; simp [hp.xa.symm]
  rcases ht with ha | ha
  · have hu := Finset.disjoint_right.mp h.bridge.arms.uv h.right.left
    have hux : u ≠ x := fun e => hg (e ▸ h.right.left)
    obtain ⟨ha',hb'⟩ := h.left.cherry_away h.first hp hd ha hu
      (Finset.mem_compl.mp h.second.left) hux (by omega)
    exact h.rally hn hX hp ha' hb'
  · have hy := Finset.disjoint_left.mp h.bridge.arms.uv h.left.left
    have hyx : y ≠ x := fun e => hd (e ▸ h.left.left)
    obtain ⟨ha',hb'⟩ := h.right.cherry_away h.second hp hg ha hy
      (fun he => Finset.mem_compl.mp he h.first.left) hyx (by rw [Finset.card_compl]; omega)
    exact h.swap.rally hn hX hp ha' hb'

theorem interior_single (hn : NoRally T T') (hX : 9 < Fintype.card X) : InteriorSingle T T' := by
  intro x a b D F G hp h hpair n hr
  have hc : (D.card = 2 ∧ 4 ≤ F.card) ∨ (F.card = 2 ∧ 4 ≤ D.card) :=
    hpair.imp PairArm.size PairArm.size
  have hrun : Run T T' D F 2 := by
    rcases hpair with hq | hq
    · obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hq.path
      exact hh
    · obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hq.path
      exact hh.flip
  obtain ⟨y,z,L,M,hl,hf⟩ := hrun.wings h.first.left h.first.right
  obtain ⟨u,v,R,N,hg,hs⟩ := hr.wings h.second.left h.second.right
  have hcross : Crossing T T' x y z u v D G F L R M N :=
    ⟨h,hl,hg,hf,hs,hc.imp (fun e => .inl e.1) (fun e => .inl e.1)⟩
  exact hcross.elim hn hX hp hc

theorem interior_ok (hn : NoRally T T') (hX : 9 < Fintype.card X) : InteriorOK T T' :=
  interior_of_single hn.toNoShadows (interior_single hn hX)

end WantedExt.Biology.TBRKernelWanted.Kernel
