/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelShadow

/-!
# Deleting next to a barrier with a side branch
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x d a b c : X} {M N L : Finset X} {P : Finset (Finset X)}

def FreeSide (T T' : UnrootedBinaryTree X) (x : X) (M : Finset X) : Prop :=
  ∃ a b c, Barrier T' T Mᶜ a b c ∧ x ∉ ({c, b, a} : Finset X)

theorem FreeSide.block (h : FreeSide T T' x M) (hp : IsForestFamilyOff T T' x P) :
    Uncross T T' x P M := by
  obtain ⟨a, b, c, hg, hx⟩ := h
  obtain ⟨Q, hq, hc, hm⟩ := hg.block hx hp.flip
  exact ⟨Q, hq.flip, hc, fun D hd he => hm D hd he.compl⟩

structure ShadowLink (T T' : UnrootedBinaryTree X) (L : Finset X) (d x a b c : X) : Prop where
  nd : d ∉ L
  nx : x ∉ insert d L
  cherry : {x, d} ∈ edgeSplits T
  before : ChainCond T' L
  middle : ChainCond T' (insert d L)
  branch : (∃ M, FreeSide T T' x M ∧ Shadow T T' (insert x (insert d L)) a b c M ∅) ∨
    (∃ N, FreeSide T' T x N ∧ Shadow T T' (insert x (insert d L)) a b c ∅ N)

theorem ShadowLink.maf_eq (h : ShadowLink T T' L d x a b c) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  obtain ⟨P, hp, hc⟩ := exists_family_off hd hd'
  refine le_antisymm ?_ (mafNumber_le_of_deletesTo hd hd')
  have trivial : ∀ A : Finset X, ¬ Across ∅ A := by simp [Across]
  have hx := Finset.mem_insert_self x (insert d L)
  rcases h.branch with ⟨M, hm, hg⟩ | ⟨N, hn, hg⟩
  · obtain ⟨Q, hq, hqp, he⟩ := hm.block hp
    obtain ⟨R, hr, hrq, hs⟩ := hg.block hq hx he (fun A _ => trivial A)
    have := restore_guarded_link h.nd h.nx h.cherry h.before h.middle hg.gate.edge hr hs
    omega
  · obtain ⟨Q, hq, hqp, he⟩ := hn.block hp.flip
    obtain ⟨R, hr, hrq, hs⟩ := hg.block hq.flip hx (fun A _ => trivial A) he
    have := restore_guarded_link h.nd h.nx h.cherry h.before h.middle hg.gate.edge hr hs
    omega

namespace Queries

variable {Γ : Context} {s t r : Term Γ Side} {u v y z w : Term Γ Leaf}

theorem freeSide (i : Bool) (hx : Name Γ u) (hm : Store Γ s) :
    Test Γ (fun I e => FreeSide (tree i I) (tree (!i) I) (u I e) (s I e)) := by
  unfold FreeSide
  apply exLeaf
  apply exLeaf
  apply exLeaf
  have ha := ((here Γ).up taxa).up taxa
  have hb := (here (bind Γ taxa)).up taxa
  have hc := here (bind (bind Γ taxa) taxa)
  have hM := (((hm.up taxa).up taxa).up taxa).compl
  have hu := ((hx.up taxa).up taxa).up taxa
  exact (barrier i hM ha hb hc).and (hu.mem ((pair hb ha).insert hc)).not

theorem gate (hs : Store Γ s) (ha : Name Γ y) (hb : Name Γ z) :
    Test Γ (fun I e => PairGate I.T I.T' (s I e) (y I e) (z I e)) := by
  have h₁ := (ha.mem hs).not.and ((hb.mem (hs.insert ha)).not.and ((pair ha hb).edge true))
  have h₂ := (hs.edge false).and (((hs.insert ha).edge false).and
    (((hs.insert ha).insert hb).cond false))
  refine (h₁.and h₂).congr fun _ _ => ?_
  constructor
  · rintro ⟨⟨a, b, c⟩, d, f, g⟩; exact ⟨a, b, c, d, f, g⟩
  · rintro ⟨a, b, c, d, f, g⟩; exact ⟨⟨a, b, c⟩, d, f, g⟩

theorem shadow (hs : Store Γ s) (ha : Name Γ y) (hb : Name Γ z) (hc : Name Γ w)
    (hm : Store Γ t) (hn : Store Γ r) : Test Γ (fun I e =>
      Shadow I.T I.T' (s I e) (y I e) (z I e) (w I e) (t I e) (r I e)) := by
  have hk := (pair hb ha).insert hc
  have h₁ := (gate hs ha hb).and (hc.mem ((hs.insert ha).insert hb)).not
  have h₂ := (hm.cond true).and (hn.cond false)
  have h₃ := ((hk.union hm).cond true).and (((hk.union hs).union hn).cond false)
  have h₄ := ((hm.inter hk).eq (empty Γ)).and ((hn.inter hk).eq (empty Γ))
  refine (h₁.and (h₂.and (h₃.and h₄))).congr fun _ _ => ?_
  constructor
  · rintro ⟨⟨a,b⟩, ⟨c,d⟩, ⟨e,f⟩, g,h⟩
    exact ⟨a,b,c,d,e,f,Finset.disjoint_iff_inter_eq_empty.mpr g,
      Finset.disjoint_iff_inter_eq_empty.mpr h⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨⟨a,b⟩, ⟨c,d⟩, ⟨e,f⟩, Finset.disjoint_iff_inter_eq_empty.mp g,
      Finset.disjoint_iff_inter_eq_empty.mp h⟩

theorem shadowLink (hl : Store Γ s) (hd : Name Γ v) (hx : Name Γ u) (ha : Name Γ y)
    (hb : Name Γ z) (hc : Name Γ w) : Test Γ (fun I e =>
      ShadowLink I.T I.T' (s I e) (v I e) (u I e) (y I e) (z I e) (w I e)) := by
  let S : Term Γ Side := fun I e => insert (u I e) (insert (v I e) (s I e))
  have hs : Store Γ S := (hl.insert hd).insert hx
  have h₁ := (hd.mem hl).not.and ((hx.mem (hl.insert hd)).not.and ((pair hx hd).edge true))
  have h₂ := (hl.cond false).and ((hl.insert hd).cond false)
  have h₃ : Test Γ (fun I e => ∃ M, ChainCond I.T M ∧ FreeSide I.T I.T' (u I e) M ∧
      Shadow I.T I.T' (S I e) (y I e) (z I e) (w I e) M ∅) := by
    apply exCluster true
    have hm := clusterHere Γ true
    exact (freeSide true (hx.up _) hm).and (shadow (hs.up _) (ha.up _) (hb.up _)
      (hc.up _) hm (empty _))
  have h₄ : Test Γ (fun I e => ∃ N, ChainCond I.T' N ∧ FreeSide I.T' I.T (u I e) N ∧
      Shadow I.T I.T' (S I e) (y I e) (z I e) (w I e) ∅ N) := by
    apply exCluster false
    have hn := clusterHere Γ false
    exact (freeSide false (hx.up _) hn).and (shadow (hs.up _) (ha.up _) (hb.up _)
      (hc.up _) (empty _) hn)
  refine (h₁.and (h₂.and (h₃.or h₄))).congr fun _ _ => ?_
  constructor
  · rintro ⟨⟨a,b,c⟩, ⟨d,e⟩, ⟨M, -, hm⟩ | ⟨N, -, hn⟩⟩
    · exact ⟨a,b,c,d,e,.inl ⟨M,hm⟩⟩
    · exact ⟨a,b,c,d,e,.inr ⟨N,hn⟩⟩
  · rintro ⟨a,b,c,d,e,⟨M,hm,hg⟩ | ⟨N,hn,hg⟩⟩
    · exact ⟨⟨a,b,c⟩,⟨d,e⟩,.inl ⟨M,hg.left,hm,hg⟩⟩
    · exact ⟨⟨a,b,c⟩,⟨d,e⟩,.inr ⟨N,hg.right,hn,hg⟩⟩

end Queries

open Queries

def shadowTest : LeafTest := fun I x => ∃ L, ChainCond I.T' L ∧ ∃ d a b c,
  ShadowLink I.T I.T' L d x a b c

theorem shadowTest_sound : (dropRule 0 shadowTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨L, -, d, a, b, c, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem shadowTest_simpl : ∃ f, (dropRule 0 shadowTest).SImpl f := by
  refine test_drop 0 ?_ ?_
  · unfold shadowTest
    apply exCluster false
    apply exLeaf
    apply exLeaf
    apply exLeaf
    apply exLeaf
    let Γ := Queries.bind initial taxa
    let Δ := Queries.bind Γ (clusters false)
    have hl := ((((clusterHere Γ false).up taxa).up taxa).up taxa).up taxa
    have hd := (((here Δ).up taxa).up taxa).up taxa
    have hx := (((((here initial).up (clusters false)).up taxa).up taxa).up taxa).up taxa
    have ha := ((here (Queries.bind Δ taxa)).up taxa).up taxa
    have hb := (here (Queries.bind (Queries.bind Δ taxa) taxa)).up taxa
    exact shadowLink hl hd hx ha hb (here _)
  · rintro I x ⟨L, -, d, a, b, c, h⟩
    have hxd : x ≠ d := fun e => h.nx (by simp [e])
    obtain ⟨y, hy⟩ := compl_nonempty_of_mem_edgeSplits h.cherry
    have := Finset.card_le_univ (insert y ({x, d} : Finset (Fin I.m)))
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hy), Finset.card_pair hxd,
      Fintype.card_fin] at this
    omega

def shadowRule : Rule := (dropRule 0 shadowTest).union (dropRule 0 shadowTest).exchange

theorem shadowRule_both : shadowRule.Sound ∧ ∃ f, shadowRule.SImpl f := by
  obtain ⟨f, hf⟩ := shadowTest_simpl
  exact ⟨shadowTest_sound.union shadowTest_sound.exchange, _, hf.union hf.exchange⟩

structure NoShadows (T T' : UnrootedBinaryTree X) : Prop extends Tight T T' where
  shadow : ∀ L d x a b c, ¬ ShadowLink T T' L d x a b c
  shadow' : ∀ L d x a b c, ¬ ShadowLink T' T L d x a b c

theorem NoShadows.flip (h : NoShadows T T') : NoShadows T' T :=
  ⟨h.toTight.flip, h.shadow', h.shadow⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
