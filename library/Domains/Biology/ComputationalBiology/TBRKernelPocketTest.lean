/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPocket

/-!
# Detecting a four-leaf side beside a singleton break
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

namespace Queries

variable {Γ : Context} {x d a b y z : Term Γ Leaf}

theorem pocket (hx : Name Γ x) (hd : Name Γ d) (ha : Name Γ a) (hb : Name Γ b)
    (hy : Name Γ y) (hz : Name Γ z) : Test Γ (fun I e =>
      Pocket I.T I.T' (x I e) (d I e) (a I e) (b I e) (y I e) (z I e)) := by
  have hk := ((pair hy hz).insert hd).insert hx
  have h₁ := (hk.edge false).and ((ha.mem hk).not.and (hb.mem hk).not)
  have h₂ := (hd.eq hy).not.and ((hy.eq hx).not.and (((pair hd hy).edge true).and h₁))
  refine ((routeEnd hx hd ha hb).and h₂).congr fun _ _ => ?_
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩

end Queries

open Queries

def pocketTest : LeafTest := fun I x => ∃ d a b y z, Pocket I.T I.T' x d a b y z

theorem pocketTest_sound : (dropRule 1 pocketTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨_,_,_,_,_,h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem pocketTest_simpl : ∃ f, (dropRule 1 pocketTest).SImpl f := by
  refine test_drop 1 ?_ ?_
  · unfold pocketTest
    apply exLeaf
    apply exLeaf
    apply exLeaf
    apply exLeaf
    apply exLeaf
    let Γ := Queries.bind initial taxa
    let Δ := Queries.bind Γ taxa
    let Θ := Queries.bind Δ taxa
    have hx := (((((here initial).up taxa).up taxa).up taxa).up taxa).up taxa
    have hd := ((((here Γ).up taxa).up taxa).up taxa).up taxa
    have ha := (((here Δ).up taxa).up taxa).up taxa
    exact pocket hx hd ha (((here Θ).up taxa).up taxa) ((here (Queries.bind Θ taxa)).up taxa)
      (here _)
  · rintro I x ⟨d,a,b,y,z,h⟩
    have := Finset.card_le_univ ({x,a,b} : Finset (Fin I.m))
    rw [Finset.card_insert_of_notMem (by simp [h.front.pair.xa,h.front.pair.xb]),
      Finset.card_pair h.front.pair.ab, Fintype.card_fin] at this
    omega

def pocketRule : Rule := (dropRule 1 pocketTest).union (dropRule 1 pocketTest).exchange

theorem pocketRule_both : pocketRule.Sound ∧ ∃ f, pocketRule.SImpl f := by
  obtain ⟨f,hf⟩ := pocketTest_simpl
  exact ⟨pocketTest_sound.union pocketTest_sound.exchange, _, hf.union hf.exchange⟩

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N : Finset X} {x d a b y z : X}

structure NoPockets (T T' : UnrootedBinaryTree X) : Prop extends NoPartners T T' where
  pocket : ∀ x d a b y z, ¬ Pocket T T' x d a b y z
  pocket' : ∀ x d a b y z, ¬ Pocket T' T x d a b y z

theorem NoPockets.flip (h : NoPockets T T') : NoPockets T' T :=
  ⟨h.toNoPartners.flip,h.pocket',h.pocket⟩

theorem SingleFront.triple_size (h : SingleFront T T' x d a b) :
    ({b,a,x} : Finset X).card = 3 := by
  simp [h.pair.ab.symm,h.pair.xa.symm,h.pair.xb.symm]

theorem SingleFront.on_other (h : SingleFront T T' x d a b) (hX : 5 < Fintype.card X)
    (h' : Junction T T' {d} {d,x} U M V N) (ha : a ∉ M) : a ∈ N ∧ b ∈ N := by
  have hda : d ≠ a := fun he => h.other (by simp [he])
  have hm : a ∈ M ∪ N := by rw [h'.right.union]; simp [hda.symm,h.pair.xa.symm]
  have hn := (Finset.mem_union.mp hm).resolve_left ha
  exact ⟨hn,h.coherent hX h'.right.swap h'.second.right h'.first.right hn⟩

theorem Junction.single_same (h : Junction T T' D E U M V N) (hn : NoPockets T T')
    (hX : 5 < Fintype.card X) (h₁ : SingleArm T T' D E) (h₂ : SingleArm T T' U M) : False := by
  obtain ⟨d,x,a,b,rfl,rfl,hf⟩ := h₁
  obtain ⟨y,z,p,q,rfl,rfl,_⟩ := h₂
  have hdy : d ≠ y := by simpa using h.left.du
  have ht : {d,y} ∈ edgeSplits T := by simpa using h.left.edge h.second.left
  have hy := pair_misses hX ht hf.pair.triple hf.triple_size hf.other
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  have hna : a ∉ ({y,z} : Finset X) := by
    intro ha
    have hb := hf.coherent hX h.right h.first.right h.second.right ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    exact hf.pair.ab ((ha.resolve_left (Ne.symm hy.2.1)).trans (hb.resolve_left
      (Ne.symm hy.1)).symm)
  obtain ⟨ha,hb⟩ := hf.on_other hX h hna
  have heq : Nᶜ = ({x,d,y,z} : Finset X) := by
    ext w
    rw [h.right.mem]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have he : {x,d,y,z} ∈ edgeSplits T' := heq ▸ h.second.compl.right
  exact hn.pocket x d a b y z ⟨hf.routeEnd,hdy,hy.2.2,ht,he,by rw [← heq]; simp [ha],
    by rw [← heq]; simp [hb]⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
