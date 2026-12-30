/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCapped
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A pair next to a protected leaf

Two leaves on either side of a break allow a choice of which side to shorten. When a
protected leaf is adjacent to a pair we use the pair nearer it as the gate, removing
a leaf from the other pair. If the protecting triple contains that leaf, a nonempty
third arm would give a reversal instead.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N S R L : Finset X} {x d a b c : X}

theorem PairArm.size (h : PairArm T T' U M) : U.card = 2 ∧ 4 ≤ M.card := by
  obtain ⟨d,x,a,b,h,rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, hd, hx, ha, hb, _⟩ := chain_facts h.chain
  have hsub : [d,x,a,b].toFinset ⊆ M := by
    simp only [Finset.mem_compl, not_not] at hd hx ha hb
    simp [Finset.insert_subset_iff, hd, hx, ha, hb]
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.chain.1] at hle
  exact ⟨Finset.card_pair (chain_facts h.chain).1.symm, hle⟩

theorem PairArm.bound (h : PairArm T T' U M) (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (ha : Aligned T T' U M) : -4 ≤ value T T' U M := by
  have hsize := h.size
  have hc : ¬ CommonLeaf U M := by
    rintro ⟨_, rfl, _⟩
    simp at hsize
  have aux : ∀ {A B : Finset X} {W W' : UnrootedBinaryTree X}, Light W W' A B → A.card = 1 := by
    rintro A B W W' (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl, _⟩) <;> simp
  by_contra! he
  rcases (value_low hX hn ha hc (by omega)).2.2 he with hl | hl <;> have := aux hl <;> omega

theorem PairArm.reverse (h : Front T T' d x a b {x, d} M) :
    ∃ L, b ∉ L ∧ a ∉ insert b L ∧ {a,b} ∈ edgeSplits T ∧ ChainCond T' L ∧
      ChainCond T' (insert b L) ∧ PairGate T T' (insert a (insert b L)) x d ∧
      insert d (insert x (insert a (insert b L))) = M := by
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, hd, hx, ha, hb, _, h₁, h₂, h₃, h₄⟩ := chain_facts h.chain
  obtain ⟨_, hp, hp'⟩ := h.ends.resolve_right (by
    rintro ⟨he,-⟩
    have : x ∈ ({d} : Finset X) := he ▸ (show x ∈ ({x,d} : Finset X) by simp)
    exact hdx (Finset.mem_singleton.mp this).symm)
  let J := insert x (insert d Mᶜ)
  let L := (insert b (insert a J))ᶜ
  have hx' : x ∉ insert d Mᶜ := by simp [hdx.symm, hx]
  have ha' : a ∉ J := by simp [J, hda.symm, hxa.symm, ha]
  have hb' : b ∉ insert a J := by simp [J, hdb.symm, hxb.symm, hab.symm, hb]
  have hl₁ : insert b L = (insert a J)ᶜ := (flip_step hb').symm
  have hl₂ : insert a (insert b L) = Jᶜ := by rw [hl₁, ← flip_step ha']
  have hl₃ : insert x (insert a (insert b L)) = (insert d Mᶜ)ᶜ := by rw [hl₂, ← flip_step hx']
  have hl₄ : insert d (insert x (insert a (insert b L))) = M := by
    rw [hl₃, ← flip_step hd, compl_compl]
  refine ⟨L, by simp [L], by rw [hl₁]; simp, hp', h₄.flip, by rw [hl₁]; exact h₃.flip,
    ⟨by rw [hl₂]; simp [J], by rw [hl₃]; simp, hp, ?_, ?_, ?_⟩, hl₄⟩
  · rw [hl₂]; exact compl_mem_edgeSplits (h₂.mem (Finset.mem_insert_self _ _) ha')
  · rw [hl₃]; exact compl_mem_edgeSplits (h₁.mem (Finset.mem_insert_self _ _) hx')
  · rw [hl₄]
    intro hm hm'
    simpa using compl_mem_edgeSplits ((chain_facts h.chain).2.2.2.2.2.2.2.2.2.2.1 hm'
      (by simpa using hm))

theorem PairArm.rule_cond (h : Front T T' d x a b {x,d} M) (hn : NoShadows T T')
    (h₁ : ChainCond T R) (h₂ : ChainCond T' S) (hprot :
      (FreeSide T T' a R ∧ S = ∅) ∨ (FreeSide T' T a S ∧ R = ∅))
    (hc : c ∉ M) (hr : Disjoint R {c,d,x}) (hs : Disjoint S {c,d,x})
    (ht : {c,d,x} ∪ R ∈ edgeSplits T) (ht' : ChainCond T' (insert c M ∪ S)) : False := by
  obtain ⟨L, hb, ha, hp, hl, hl', hg, he⟩ := PairArm.reverse h
  have hh : Shadow T T' (insert a (insert b L)) x d c R S := by
    refine ⟨hg, by rwa [he], h₁, h₂, fun _ _ => ht, ?_, hr, hs⟩
    have he' : ({c,d,x} : Finset X) ∪ insert a (insert b L) = insert c M := by
      rw [Finset.insert_union, Finset.insert_union, Finset.singleton_union, he]
    rw [he']
    exact ht'
  apply hn.shadow L b a x d c
  refine ⟨hb, ha, hp, hl, hl', ?_⟩
  rcases hprot with ⟨hR,rfl⟩ | ⟨hS,rfl⟩
  · exact .inl ⟨R,hR,hh⟩
  · exact .inr ⟨S,hS,hh⟩

theorem PairArm.rule (h : Front T T' d x a b {x,d} M) (hn : NoShadows T T')
    (h₁ : ChainCond T R) (h₂ : ChainCond T' S) (hprot :
      (FreeSide T T' a R ∧ S = ∅) ∨ (FreeSide T' T a S ∧ R = ∅))
    (hc : c ∉ M) (hr : Disjoint R {c,d,x}) (hs : Disjoint S {c,d,x})
    (ht : {c,d,x} ∪ R ∈ edgeSplits T) (ht' : insert c M ∪ S ∈ edgeSplits T') : False :=
  PairArm.rule_cond h hn h₁ h₂ hprot hc hr hs ht (fun _ _ => ht')

theorem Junction.capped_pair (h : Junction T T' D E U M V N) (hn : NoShadows T T')
    (hl : Capped T T' D E) (hp : PairArm T T' U M) : False := by
  obtain ⟨c,S,rfl,rfl,hc,hs⟩ := hl
  obtain ⟨d,x,a,b,hp,rfl⟩ := hp
  obtain ⟨_, _, _, _, _, _, hd, hx, ha, _⟩ := chain_facts hp.chain
  simp only [Finset.mem_compl, not_not] at hd hx ha
  have hcm : c ∉ M := Finset.disjoint_left.mp h.right.du (Finset.mem_insert_self _ _)
  have hdis : Disjoint S M := h.right.du.mono_left (Finset.subset_insert _ _)
  have hed : {c,d,x} ∈ edgeSplits T := by
    rw [Finset.pair_comm d x]
    simpa only [Finset.singleton_union] using h.left.edge h.second.left
  have hed' : insert c M ∪ S ∈ edgeSplits T' := by
    rw [Finset.insert_union, Finset.union_comm M S, ← Finset.insert_union]
    exact h.right.edge h.second.right
  have hfree : FreeSide T' T a S := by
    obtain ⟨p,q,r,hg⟩ := hs
    exact ⟨p,q,r,hg,fun he => Finset.disjoint_right.mp hdis ha (Heavy.inside hg he)⟩
  exact PairArm.rule hp hn (R := ∅) (S := S) (by simp [ChainCond]) (fun _ _ => hs.split.1)
    (.inr ⟨hfree,rfl⟩) hcm (by simp)
    (by simp [hc, Finset.disjoint_right.mp hdis hd, Finset.disjoint_right.mp hdis hx])
    (by simpa using hed) hed'

theorem Junction.pair_capped_opposite (h : Junction T T' D E U M V N) (hn : NoShadows T T')
    (hl : Capped T' T E D) (hp : PairArm T T' U M) : 0 ≤ value T T' V N := by
  obtain ⟨c,R,rfl,rfl,hc,hr⟩ := hl
  obtain ⟨d,x,a,b,hp,rfl⟩ := hp
  have hcm : c ∉ M := Finset.disjoint_singleton_left.mp h.right.du
  have hdis : Disjoint R {x,d} := h.left.du.mono_left (Finset.subset_insert _ _)
  obtain ⟨L,L',n,hv⟩ := h.second.strip
  cases n with
  | zero => exact value_no_run hn.toBasicReduced h.second hv
  | succ n =>
    have ha : a ∉ R := by
      intro he
      have hr₀ : Run T T' (insert c R) {c} 1 := Run.step c
        (Run.nil (T := T) (T' := T') (D := R) (D' := ∅) (fun _ _ => hr.split.1)
          (by simp [ChainCond])) hc (by simp)
        (fun _ _ => h.centre.left) (fun _ _ => h.centre.right)
      exact hp.no_terminal hn.reversed h.left.rotate.swap h.right.rotate.swap
        (Finset.mem_insert_of_mem he) hr₀ (Finset.card_singleton _) hv.run
    have hed : {c,d,x} ∪ R ∈ edgeSplits T := by
      have ht := h.left.edge h.second.left
      rwa [Finset.pair_comm d x, Finset.insert_union, Finset.union_comm _ R, ← Finset.insert_union]
    have hed' : insert c M ∪ ∅ ∈ edgeSplits T' := by
      simpa only [Finset.union_empty, Finset.singleton_union] using h.right.edge h.second.right
    have hfree : FreeSide T T' a R := by
      obtain ⟨p,q,r,hg⟩ := hr
      exact ⟨p,q,r,hg,fun he => ha (Heavy.inside hg he)⟩
    exact (PairArm.rule hp hn (R := R) (S := ∅) (fun _ _ => hr.split.1) (by simp [ChainCond])
      (.inl ⟨hfree,rfl⟩) hcm (by rw [Finset.pair_comm d x]; simp [hc, hdis]) (by simp)
      hed hed').elim

def SingleOK (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ D E U M V N, Junction T T' D E U M V N → SingleArm T T' D E →
    (Burden T T' U M ∨ Burden T' T M U) →
    -9 ≤ value T T' D E + value T T' U M + value T T' V N

theorem Capped.burden (hc : Capped T T' D E) (ha : Aligned T T' D E) : Burden T T' D E := by
  obtain ⟨d,S,rfl,rfl,hd,x,a,b,hg⟩ := hc
  have hf := hg.front (Finset.mem_compl.mpr hd) (by simpa using ha.right)
  exact .inl ⟨d,x,a,b,by simpa using hf⟩

theorem Capped.bound (hc : Capped T T' D E) (ha : Aligned T T' D E)
    (hn : BasicReduced T T') (hX : 5 < Fintype.card X) : -5 ≤ value T T' D E := by
  by_cases hl : value T T' D E < -3
  · refine (value_low hX hn ha ?_ hl).1
    obtain ⟨d,S,rfl,rfl,hd,hs⟩ := hc
    have := hs.split.2
    rintro ⟨x, -, he⟩
    have hh := congrArg Finset.card he
    rw [Finset.card_insert_of_notMem hd, Finset.card_singleton] at hh
    omega
  · omega

theorem noDoubleCost_of_single (hn : NoShadows T T') (hX : 5 < Fintype.card X)
    (hs : SingleOK T T') (hs' : SingleOK T' T) : NoDoubleCost T T' := by
  intro D E U M V N h hl hb
  rcases hl.cases with h₁ | h₁
  · have hc := h₁.burden h.centre
    rcases hb with hb | hb
    · rcases hb.cases with h₂ | h₂ | h₂
      · exact (h.capped_same hn.toReduced h₁ h₂).elim
      · have := hs _ _ _ _ _ _ h.rotate.swap h₂ (.inl hc)
        omega
      · exact (h.capped_pair hn h₁ h₂).elim
    · rcases hb.cases with h₂ | h₂ | h₂
      · exact (h.capped_opposite hn.toReduced h₁ h₂).elim
      · have hh := hs' _ _ _ _ _ _ h.flip.rotate.swap h₂ (.inr hc)
        rw [value_flip h.first hn.toBasicReduced, value_flip h.centre hn.toBasicReduced,
          value_flip h.second hn.toBasicReduced] at hh
        omega
      · have hu := h₂.bound hX hn.toBasicReduced.flip h.first.flip
        have hv := h.flip.pair_capped_opposite hn.flip h₁ h₂
        rw [value_flip h.second hn.toBasicReduced] at hv
        rw [value_flip h.first hn.toBasicReduced] at hu
        have := h₁.bound h.centre hn.toBasicReduced hX
        omega
  · exact hs _ _ _ _ _ _ h h₁ hb

theorem balanced_of_single (hn : NoShadows T T') (hX : 5 < Fintype.card X)
    (hs : SingleOK T T') (hs' : SingleOK T' T) (hb : BridgeOK T T') (hb' : BridgeOK T' T)
    {C : Finset X} (hc : 1 < C.card) (hag : PairsAgree T T' C) : Balanced T T' C :=
  balanced_of_local hX hn.toTight (noDoubleCost_of_single hn hX hs hs')
    (noDoubleCost_of_single hn.flip hX hs' hs) hb hb' hc hag

end WantedExt.Biology.TBRKernelWanted.Kernel
