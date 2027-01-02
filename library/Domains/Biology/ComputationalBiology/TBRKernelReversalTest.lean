/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelReversal

/-!
# Detecting a reversal next to a break
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

namespace Queries

variable {Γ : Context} {s t u : Term Γ Side} {x d w v a b : Term Γ Leaf}

theorem Store.erase (hs : Store Γ s) (hx : Name Γ x) :
    Store Γ (fun I e => (s I e).erase (x I e)) := by
  apply Store.ofMem
  exact (((here Γ).eq (hx.up taxa)).not.and ((here Γ).mem (hs.up taxa))).congr fun _ _ =>
    Finset.mem_erase.symm

theorem sideOff (i : Bool) (hx : Name Γ x) (hs : Store Γ s) :
    Test Γ (fun I e => SideOff (tree i I) (x I e) (s I e)) := by
  unfold SideOff
  apply exCluster i
  apply allLeaf
  have hz := here (bind Γ (clusters i))
  have hn := (hz.eq ((hx.up (clusters i)).up taxa)).not
  exact hn.imp ((hz.mem ((clusterHere Γ i).up taxa)).iff (hz.mem ((hs.up (clusters i)).up taxa)))

theorem corridor (i : Bool) (hx : Name Γ x) (hd : Name Γ d) (hw : Name Γ w) (hv : Name Γ v)
    (hs : Store Γ s) (ht : Store Γ t) : Test Γ (fun I e =>
      Corridor (tree i I) (x I e) (d I e) (w I e) (v I e) (s I e) (t I e)) := by
  have h₁ := (hx.eq hd).not.and ((hx.eq hw).not.and (hd.eq hw).not)
  have h₂ := (hv.mem hs).and ((hx.mem hs).not.and ((hd.mem hs).not.and (hw.mem hs).not))
  have h₃ := (hd.mem ht).not.and ((hw.mem ht).not.and ((hs.inter ht).eq (empty Γ)))
  have h₄ : Test Γ (fun I e => ∀ z, z ≠ x I e → z ≠ d I e → z ≠ w I e →
      z ∈ s I e ∨ z ∈ t I e) := by
    apply allLeaf
    have hz := here Γ
    exact (hz.eq (hx.up taxa)).not.imp ((hz.eq (hd.up taxa)).not.imp
      ((hz.eq (hw.up taxa)).not.imp ((hz.mem (hs.up taxa)).or (hz.mem (ht.up taxa)))))
  have h₅ := (hs.edge i).and (((hs.erase hv).cond i).and
    ((ht.cond i).and (sideOff i hx (hs.insert hd))))
  refine (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).congr fun _ _ => ?_
  constructor
  · rintro ⟨⟨a,b,c⟩, ⟨d,e,f,g⟩, ⟨h,j,k⟩, l,m,n,o,p⟩
    exact ⟨a,b,c,d,e,f,g,h,j,Finset.disjoint_iff_inter_eq_empty.mpr k,l,m,n,o,p⟩
  · rintro ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o,p⟩
    exact ⟨⟨a,b,c⟩, ⟨d,e,f,g⟩, ⟨h,j,Finset.disjoint_iff_inter_eq_empty.mp k⟩, l,m,n,o,p⟩

theorem corridorSides (hx : Name Γ x) (hd : Name Γ d) (hw : Name Γ w) (hv : Name Γ v)
    (ha : Name Γ a) (hb : Name Γ b) (hs : Store Γ s) :
    Test Γ (fun I e => ∃ L R M, Corridor I.T (x I e) (d I e) (w I e) (v I e) L R ∧
      Corridor I.T' (x I e) (w I e) (d I e) (v I e) M (s I e)ᶜ ∧ a I e ∈ R ∧ b I e ∈ R) := by
  suffices Test Γ (fun I e => ∃ L ∈ edgeSplits I.T, ∃ R, ChainCond I.T R ∧
      ∃ M ∈ edgeSplits I.T', Corridor I.T (x I e) (d I e) (w I e) (v I e) L R ∧
        Corridor I.T' (x I e) (w I e) (d I e) (v I e) M (s I e)ᶜ ∧ a I e ∈ R ∧ b I e ∈ R) by
    refine this.congr fun _ _ => ?_
    constructor
    · rintro ⟨L, -, R, -, M, -, h⟩
      exact ⟨L, R, M, h⟩
    · rintro ⟨L, R, M, h, h', h₀⟩
      exact ⟨L, h.near, R, h.far, M, h'.near, h, h', h₀⟩
  apply exEdge true
  apply exCluster true
  apply exEdge false
  have x₀ := ((hx.up (edges true)).up (clusters true)).up (edges false)
  have d₀ := ((hd.up (edges true)).up (clusters true)).up (edges false)
  have v₀ := ((hv.up (edges true)).up (clusters true)).up (edges false)
  have w₀ := ((hw.up (edges true)).up (clusters true)).up (edges false)
  have a₀ := ((ha.up (edges true)).up (clusters true)).up (edges false)
  have b₀ := ((hb.up (edges true)).up (clusters true)).up (edges false)
  have l := ((edgeHere Γ true).up (clusters true)).up (edges false)
  have r := (clusterHere (bind Γ (edges true)) true).up (edges false)
  have m := edgeHere (bind (bind Γ (edges true)) (clusters true)) false
  have n := (((hs.up (edges true)).up (clusters true)).up (edges false)).compl
  exact (corridor true x₀ d₀ w₀ v₀ l r).and
    ((corridor false x₀ w₀ d₀ v₀ m n).and ((a₀.mem r).and (b₀.mem r)))

theorem reversal (hx : Name Γ x) (hd : Name Γ d) (ha : Name Γ a) (hb : Name Γ b)
    (hs : Store Γ s) : Test Γ (fun I e =>
      Reversal I.T I.T' (x I e) (d I e) (a I e) (b I e) (s I e)) := by
  unfold Reversal
  apply exLeaf
  apply exLeaf
  exact corridorSides ((hx.up taxa).up taxa) ((hd.up taxa).up taxa)
    ((here Γ).up taxa) (here _) ((ha.up taxa).up taxa) ((hb.up taxa).up taxa) ((hs.up taxa).up taxa)

end Queries

open Queries

def reversalTest : LeafTest := fun I x =>
  ∃ L, ChainCond I.T' L ∧ ∃ d a b, IsChain I.T' L [d, x, a, b] ∧ Broken I.T x d a b ∧
    Reversal I.T I.T' x d a b (insert x (insert d L))

theorem reversalTest_sound : (dropRule 0 reversalTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨L, -, d, a, b, hch, hb, h⟩ hd hd'
  exact h.maf_eq hb hch hd hd'

theorem Queries.testReversal {Γ : Context} {x : Term Γ Leaf} (hx : Name Γ x) :
    Test Γ (fun I v => reversalTest I (x I v)) := by
  unfold reversalTest
  apply exCluster false
  apply exLeaf
  apply exLeaf
  apply exLeaf
  let Δ := Queries.bind Γ (clusters false)
  have hL := (((clusterHere Γ false).up taxa).up taxa).up taxa
  have hd := ((here Δ).up taxa).up taxa
  have ha := (here (Queries.bind Δ taxa)).up taxa
  have hb := here (Queries.bind (Queries.bind Δ taxa) taxa)
  have hx' := (((hx.up (clusters false)).up taxa).up taxa).up taxa
  have ht := testChain false hL hd hx' ha hb
  have h₁ := ((pair hx' hd).edge true).and ((pair ha hb).edge true)
  have h₂ := ((pair ha hx').edge true).and (((pair ha hx').insert hb).edge true)
  have hf := reversal hx' hd ha hb ((hL.insert hd).insert hx')
  exact ht.and ((h₁.or h₂).and hf)

theorem reversalTest_simpl : ∃ f, (dropRule 0 reversalTest).SImpl f := by
  refine test_drop 0 (testReversal (here initial)) ?_
  rintro I x ⟨L, -, d, a, b, h, -⟩
  have := List.Nodup.length_le_card h.1
  simp only [List.length_cons, List.length_nil, Fintype.card_fin] at this
  omega

def reversalRule : Rule := (dropRule 0 reversalTest).union (dropRule 0 reversalTest).exchange

theorem reversalRule_both : reversalRule.Sound ∧ ∃ f, reversalRule.SImpl f := by
  obtain ⟨f, hf⟩ := reversalTest_simpl
  exact ⟨reversalTest_sound.union reversalTest_sound.exchange, _, hf.union hf.exchange⟩

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}

def NoReversal (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ L d x a b, IsChain T' L [d, x, a, b] → Broken T x d a b →
    ¬ Reversal T T' x d a b (insert x (insert d L))

structure DeepReduced (T T' : UnrootedBinaryTree X) : Prop extends RouteReduced T T' where
  reversed : NoReversal T T'
  reversed' : NoReversal T' T

theorem DeepReduced.flip (h : DeepReduced T T') : DeepReduced T' T :=
  ⟨h.toRouteReduced.flip, h.reversed', h.reversed⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
