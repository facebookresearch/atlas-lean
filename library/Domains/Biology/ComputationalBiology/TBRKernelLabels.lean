/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelFrameTest

/-!
# Enumerating the possible frames

The four core leaves, a row, a column, and the side at the reduction determine the label
of every remaining leaf. Only the label of the deleted leaf itself is unconstrained.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Fork

section Labelling

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x a b : X} {S : Finset X}

def assignTags (x u v w y : X) (U V S : Finset X) (j : Tag) (z : X) : Tag :=
  if z = x then j else if z = u then 6 else if z = v then 7 else if z = w then 8 else
  if z = y then 9 else if z ∈ U then (if z ∈ S then (if z ∈ V then 1 else 2) else 0)
  else if z ∈ S then (if z ∈ V then 4 else 5) else 3

def FrameAt (T T' : UnrootedBinaryTree X) (x a b : X) (S : Finset X) (f : X → Tag) : Prop :=
  Frame T T' x f ∧ f a = 0 ∧ f b = 0 ∧ ∀ z, z ≠ x → (z ∈ S ↔ col 0 (f z) = false)

def HasFrame (T T' : UnrootedBinaryTree X) (x a b : X) (S : Finset X) : Prop :=
  ∃ f, FrameAt T T' x a b S f

theorem hasFrame_iff : HasFrame T T' x a b S ↔
    ∃ U, ChainCond T U ∧ ∃ V, ChainCond T' V ∧ ∃ u v w y, ∃ j,
      FrameAt T T' x a b S (assignTags x u v w y U V S j) := by
  constructor
  · rintro ⟨f, h, ha, hb, hs⟩
    obtain ⟨U, hu, hu'⟩ := h.left 0
    obtain ⟨V, hv, hv'⟩ := h.right 2
    obtain ⟨u, hu₁, hu₂⟩ := h.core 6 rfl
    obtain ⟨v, hv₁, hv₂⟩ := h.core 7 rfl
    obtain ⟨w, hw₁, hw₂⟩ := h.core 8 rfl
    obtain ⟨y, hy₁, hy₂⟩ := h.core 9 rfl
    have heq : assignTags x u v w y U V S (f x) = f := by
      funext z
      by_cases hz : z = x
      · simp [assignTags, hz]
      have htag : ∀ k : Tag, inside k = true → ∀ p, p ≠ x → f p = k → (z = p ↔ f z = k) := by
        intro k hk p hp he
        exact ⟨fun eq => eq.symm ▸ he, fun hz' => h.unique z p hz hp
          (by rwa [hz']) (hz'.trans he.symm)⟩
      have eq₁ := htag 6 rfl u hu₁ hu₂
      have eq₂ := htag 7 rfl v hv₁ hv₂
      have eq₃ := htag 8 rfl w hw₁ hw₂
      have eq₄ := htag 9 rfl y hy₁ hy₂
      simp only [assignTags, hz, ↓reduceIte, eq₁, eq₂, eq₃, eq₄, hu' z hz, hv' z hz, hs z hz]
      generalize f z = k
      fin_cases k <;> decide
    exact ⟨U, hu, V, hv, u, v, w, y, f x, heq.symm ▸ (show FrameAt T T' x a b S f from
      ⟨h, ha, hb, hs⟩)⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, h⟩
    exact ⟨_, h⟩

end Labelling

namespace Queries

variable {Γ : Context} {s t r : Term Γ Side} {x y u v w a b d : Term Γ Leaf} {f : Term Γ Labels}

theorem Test.chooseTag {q : Formula Γ} {p p' : Term Γ (fun _ => Tag)}
    [∀ I v, Decidable (q I v)] (h : Test Γ q) {i : Tag}
    (ha : Test Γ (fun I v => p I v = i)) (hb : Test Γ (fun I v => p' I v = i)) :
    Test Γ (fun I v => (if q I v then p I v else p' I v) = i) :=
  ((h.and ha).or (h.not.and hb)).congr fun I v => by split_ifs <;> tauto

theorem taggedAssign (hx : Name Γ x) (hu : Name Γ u) (hv : Name Γ v) (hw : Name Γ w)
    (hy : Name Γ y) (hr : Store Γ r) (ht : Store Γ t) (hs : Store Γ s) (j : Tag) :
    Tagged Γ (fun I e => assignTags (x I e) (u I e) (v I e) (w I e) (y I e)
      (r I e) (t I e) (s I e) j) := by
  intro i
  apply Store.ofMem
  have hz := here Γ
  have hconst : ∀ k : Tag, Test (bind Γ taxa) (fun _ _ => k = i) := fun k => Test.const _ _
  suffices Test (bind Γ taxa) (fun I e => assignTags (x I e.1) (u I e.1) (v I e.1) (w I e.1)
      (y I e.1) (r I e.1) (t I e.1) (s I e.1) j e.2 = i) from this.congr fun _ _ => by simp
  unfold assignTags
  refine (hz.eq (hx.up taxa)).chooseTag (hconst j) ?_
  refine (hz.eq (hu.up taxa)).chooseTag (hconst 6) ?_
  refine (hz.eq (hv.up taxa)).chooseTag (hconst 7) ?_
  refine (hz.eq (hw.up taxa)).chooseTag (hconst 8) ?_
  refine (hz.eq (hy.up taxa)).chooseTag (hconst 9) ?_
  have h₁ := hz.mem (ht.up taxa)
  have h₂ := hz.mem (hs.up taxa)
  exact (hz.mem (hr.up taxa)).chooseTag (h₂.chooseTag (h₁.chooseTag (hconst 1) (hconst 2))
    (hconst 0)) (h₂.chooseTag (h₁.chooseTag (hconst 4) (hconst 5)) (hconst 3))

theorem testFrameAt (hx : Name Γ x) (ha : Name Γ a) (hb : Name Γ b) (hs : Store Γ s)
    (hf : Tagged Γ f) : Test Γ (fun I e => FrameAt I.T I.T' (x I e) (a I e) (b I e) (s I e)
      (f I e)) := by
  refine (hf.frame hx).and ((hf.isTag ha 0).and ((hf.isTag hb 0).and ?_))
  apply allLeaf
  have hz := here Γ
  refine (hz.eq (hx.up taxa)).not.imp ((hz.mem (hs.up taxa)).iff ?_)
  exact ((hf.up taxa).isIn hz (col 0)).not.congr fun _ _ => by simp

theorem testLabels (hx : Name Γ x) (ha : Name Γ a) (hb : Name Γ b) (hs : Store Γ s)
    (hr : Store Γ r) (ht : Store Γ t) :
    Test Γ (fun I e => ∃ u v w y, ∃ j, FrameAt I.T I.T' (x I e) (a I e) (b I e) (s I e)
      (assignTags (x I e) u v w y (r I e) (t I e) (s I e) j)) := by
  apply exLeaf
  apply exLeaf
  apply exLeaf
  apply exLeaf
  let Δ := bind (bind (bind (bind Γ taxa) taxa) taxa) taxa
  have h₁ := (((here Γ).up taxa).up taxa).up taxa
  have h₂ := ((here (bind Γ taxa)).up taxa).up taxa
  have h₃ := (here (bind (bind Γ taxa) taxa)).up taxa
  have h₄ := here (bind (bind (bind Γ taxa) taxa) taxa)
  have hx' := (((hx.up taxa).up taxa).up taxa).up taxa
  have ha' := (((ha.up taxa).up taxa).up taxa).up taxa
  have hb' := (((hb.up taxa).up taxa).up taxa).up taxa
  have hr' := (((hr.up taxa).up taxa).up taxa).up taxa
  have ht' := (((ht.up taxa).up taxa).up taxa).up taxa
  have hs' := (((hs.up taxa).up taxa).up taxa).up taxa
  refine Test.any (Γ := Δ) (P := fun j I e => FrameAt I.T I.T' (x I e.1.1.1.1)
    (a I e.1.1.1.1) (b I e.1.1.1.1) (s I e.1.1.1.1)
    (assignTags (x I e.1.1.1.1) e.1.1.1.2 e.1.1.2 e.1.2 e.2 (r I e.1.1.1.1) (t I e.1.1.1.1)
      (s I e.1.1.1.1) j)) ?_
  exact fun j => testFrameAt hx' ha' hb' hs' (taggedAssign hx' h₁ h₂ h₃ h₄ hr' ht' hs' j)

theorem testHasFrame (hx : Name Γ x) (ha : Name Γ a) (hb : Name Γ b) (hs : Store Γ s) :
    Test Γ (fun I v => HasFrame I.T I.T' (x I v) (a I v) (b I v) (s I v)) := by
  simp only [hasFrame_iff]
  apply exCluster true
  apply exCluster false
  exact testLabels ((hx.up _).up _) ((ha.up _).up _) ((hb.up _).up _) ((hs.up _).up _)
    ((clusterHere Γ true).up (clusters false)) (clusterHere (bind Γ (clusters true)) false)

end Queries

open Queries

def forkTest : LeafTest := fun I x =>
  ∃ L, ChainCond I.T' L ∧ ∃ d a b, IsChain I.T' L [d, x, a, b] ∧
    (({x, d} ∈ edgeSplits I.T ∧ {a, b} ∈ edgeSplits I.T) ∨
      ({a, x} ∈ edgeSplits I.T ∧ {b, a, x} ∈ edgeSplits I.T)) ∧
    HasFrame I.T I.T' x a b (insert x (insert d L))

theorem forkTest_sound : (dropRule 0 forkTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨L, -, d, a, b, hch, h, f, hf, ha, hb, hs⟩ hd hd'
  rcases h with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
  · exact hf.maf_eq hc hc' hch ha hb hs hd hd'
  · exact hf.maf_eq_triple hc hc' hch ha hb hs hd hd'

theorem Queries.testFork {Γ : Context} {x : Term Γ Leaf} (hx : Name Γ x) :
    Test Γ (fun I v => forkTest I (x I v)) := by
  unfold forkTest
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
  have hf := testHasFrame hx' ha hb ((hL.insert hd).insert hx')
  exact ht.and ((h₁.or h₂).and hf)

theorem forkTest_simpl : ∃ f, (dropRule 0 forkTest).SImpl f := by
  refine test_drop 0 (testFork (here initial)) ?_
  rintro I x ⟨L, -, d, a, b, h, -⟩
  have := List.Nodup.length_le_card h.1
  simp only [List.length_cons, List.length_nil, Fintype.card_fin] at this
  omega

def forkRule : Rule := (dropRule 0 forkTest).union (dropRule 0 forkTest).exchange

theorem forkRule_both : forkRule.Sound ∧ ∃ f, forkRule.SImpl f := by
  obtain ⟨f, hf⟩ := forkTest_simpl
  exact ⟨forkTest_sound.union forkTest_sound.exchange, _, hf.union hf.exchange⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
