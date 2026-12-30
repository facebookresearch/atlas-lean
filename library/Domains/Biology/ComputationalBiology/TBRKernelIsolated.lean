/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelNeighbourTest

/-!
# A three-leaf component behind a barrier

An isolated triple in the first tree which forms a three-link chain in the second tree
can lose its middle leaf: after removing the leaf, either the two others are together,
or each is a singleton, paying for a possible crossing in the second tree.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x y z : X} {K L R : Finset X} {P : Finset (Finset X)}

theorem ChainCond.separate (h : ChainCond T L) :
    ∀ A B : Finset X, A.Nonempty → B.Nonempty → A ⊆ L → B ⊆ Lᶜ → Separates T A B :=
  fun _ _ ha hb h₁ h₂ => ⟨L, h (ha.mono h₁) (hb.mono h₂), h₁, h₂⟩

theorem restore_piece (hp : IsForestFamilyOff T T' x P) (hx : x ∈ K)
    (hk : K ∈ edgeSplits T) (hag : PairsAgree T T' K) (hl : ChainCond T' L)
    (hr : ChainCond T' R) (hd : Disjoint L R) (h₁ : Disjoint K L) (h₂ : Disjoint K R)
    (hcov : ∀ z, z ∉ K → z ∈ L ∨ z ∈ R) (hpart : (P.filter (· ⊆ K)).Nonempty)
    (hpay : ∀ B ∈ P, (B ∩ L).Nonempty → (B ∩ R).Nonempty → 2 ≤ (P.filter (· ⊆ K)).card) :
    mafNumber T T' + 1 ≤ P.card := by
  classical
  have h₀ : ChainCond T (∅ : Finset X) := by simp [ChainCond]
  have h₃ : ChainCond T Kᶜ := (show ChainCond T K from fun _ _ => hk).flip
  have hq := isForestFamily_zones hp hx hag (L := ∅) (R := Kᶜ) (by simp) hd (by simp)
    (Finset.disjoint_left.mpr fun _ hk he => Finset.mem_compl.mp he hk) h₁ h₂
    (fun t ht => ⟨.inr (Finset.mem_compl.mpr ht), hcov t ht⟩)
    h₀.separate h₃.separate hl.separate hr.separate
  refine hq.mafNumber_succ_le.trans ((card_zones_le _ _).trans ?_)
  let cross := fun B : Finset X => (B ∩ L).Nonempty ∧ (B ∩ R).Nonempty
  refine sum_add_one_le_card (P := P) (zoneCount ∅ Kᶜ L R) (fun _ => False) cross (· ⊆ K)
    ?_ ?_ ?_ (by simp) ?_ ?_ (by simp) hpart
  · intro B _ hs
    exact zoneCount_eq_zero (by simp) (Finset.disjoint_left.mpr fun _ hm he =>
      Finset.mem_compl.mp he (hs hm))
  · intro B _ _ hn
    exact zoneCount_le_one (by simp) hn
  · rintro B _ hs
    exact ⟨id, fun ⟨⟨z, hz⟩, _⟩ => Finset.disjoint_left.mp h₁
      (hs (Finset.mem_inter.mp hz).1) (Finset.mem_inter.mp hz).2⟩
  · intro A ha B hb hA hB
    have aux : ∀ {A : Finset X}, cross A → Across L A := by
      rintro A ⟨hm, z, hz⟩
      rw [Finset.mem_inter] at hz
      exact ⟨hm, fun he => Finset.disjoint_right.mp hd hz.2 (he hz.1)⟩
    obtain ⟨⟨u, hu⟩, v, hv⟩ := hA
    rw [Finset.mem_inter] at hu hv
    by_contra hne
    exact (hp.sep A ha B hb hne).2.not_across
      (hl.mem hu.2 (Finset.disjoint_right.mp hd hv.2))
      (aux ⟨⟨u, Finset.mem_inter.mpr hu⟩, v, Finset.mem_inter.mpr hv⟩) (aux hB)
  · intro B hb hc _
    have h := hc.resolve_left id
    exact (zoneCount_le_two_left (by simp)).trans (hpay B hb h.1 h.2)

structure ThreeBehind (T T' : UnrootedBinaryTree X) (x y z : X) (L : Finset X) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  protect : ∃ a b c, Barrier T' T {x, y, z} a b c
  nox : x ∉ L
  noy : y ∉ L
  noz : z ∉ L
  left : ChainCond T' L
  middle : insert y L ∈ edgeSplits T'
  right : ChainCond T' (insert z (insert x (insert y L)))

theorem ThreeBehind.maf_eq (h : ThreeBehind T T' x y z L) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  obtain ⟨a, b, c, hg⟩ := h.protect
  obtain ⟨P, hp, hc⟩ := exists_family_off hd hd'
  let K : Finset X := {x, y, z}
  let R := (insert z (insert x (insert y L)))ᶜ
  have hx : x ∈ K := by simp [K]
  obtain ⟨Q, hq, hqp, hn⟩ := hg.block (Finset.disjoint_left.mp hg.disjoint hx) hp.flip
  have hf := hq.flip
  have hKL : Disjoint K L := by simp [K, h.nox, h.noy, h.noz]
  have hKR : Disjoint K R := by simp [K, R]
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr => Finset.mem_compl.mp hr
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)))
  have hcov : ∀ t, t ∉ K → t ∈ L ∨ t ∈ R := by
    intro t ht
    simp [K] at ht
    simp [R, ht]; tauto
  obtain ⟨A, ha, hy⟩ := hf.cover y h.xy.symm
  obtain ⟨B, hb, hz⟩ := hf.cover z h.xz.symm
  have hA : A ⊆ K := by_contra fun he => hn A ha ⟨⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩, he⟩
  have hB : B ⊆ K := by_contra fun he => hn B hb ⟨⟨z, Finset.mem_inter.mpr ⟨hz, by simp⟩⟩, he⟩
  have hpay : ∀ D ∈ Q, (D ∩ L).Nonempty → (D ∩ R).Nonempty → 2 ≤ (Q.filter (· ⊆ K)).card := by
    rintro D hD ⟨u, hu⟩ ⟨v, hv⟩
    rw [Finset.mem_inter] at hu hv
    have hne : A ≠ B := by
      rintro rfl
      have hne : A ≠ D := fun e => Finset.disjoint_left.mp hKL (hA (e.symm ▸ hu.1)) hu.2
      have h₁ : Across (insert y L) A := ⟨⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩,
        fun he => (show z ∉ insert y L by simp [h.yz.symm, h.noz]) (he hz)⟩
      have h₂ : Across (insert y L) D :=
        ⟨⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_insert_of_mem hu.2⟩⟩,
        fun he => Finset.mem_compl.mp hv.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (he hv.1)))⟩
      exact (hf.sep A ha D hD hne).2.not_across h.middle h₁ h₂
    exact Finset.one_lt_card_iff.mpr ⟨A, B, Finset.mem_filter.mpr ⟨ha, hA⟩,
      Finset.mem_filter.mpr ⟨hb, hB⟩, hne⟩
  have := restore_piece hf hx hg.side (pairsAgree_of_card_le_three Finset.card_le_three)
    h.left h.right.flip hLR hKL hKR hcov ⟨A, Finset.mem_filter.mpr ⟨ha, hA⟩⟩ hpay
  exact le_antisymm (by omega) (mafNumber_le_of_deletesTo hd hd')

namespace Queries

variable {Γ : Context} {s : Term Γ Side} {u v w : Term Γ Leaf}

theorem protectedTriple (hs : Store Γ s) : Test Γ (fun I e => ∃ a b c, Barrier I.T' I.T
    (s I e) a b c) := by
  apply exLeaf
  apply exLeaf
  apply exLeaf
  exact barrier true (((hs.up taxa).up taxa).up taxa) (((here Γ).up taxa).up taxa)
    ((here (bind Γ taxa)).up taxa) (here _)

theorem isolated (hu : Name Γ u) (hv : Name Γ v) (hw : Name Γ w) (hs : Store Γ s) :
    Test Γ (fun I e => ThreeBehind I.T I.T' (u I e) (v I e) (w I e) (s I e)) := by
  have h₀ := ((hu.eq hv).not).and (((hu.eq hw).not).and (hv.eq hw).not)
  have h₁ := protectedTriple ((pair hv hw).insert hu)
  have h₂ := (hu.mem hs).not.and ((hv.mem hs).not.and (hw.mem hs).not)
  have h₃ := (hs.cond false).and (((hs.insert hv).edge false).and
    ((((hs.insert hv).insert hu).insert hw).cond false))
  refine (h₀.and (h₁.and (h₂.and h₃))).congr fun I e => ?_
  constructor
  · rintro ⟨⟨a, b, c⟩, d, ⟨e, f, g⟩, h, i, j⟩; exact ⟨a, b, c, d, e, f, g, h, i, j⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j⟩; exact ⟨⟨a, b, c⟩, d, ⟨e, f, g⟩, h, i, j⟩

end Queries

def isolatedTest : LeafTest := fun I x =>
  ∃ L, ChainCond I.T' L ∧ ∃ y z, ThreeBehind I.T I.T' x y z L

theorem isolatedTest_sound : (dropRule 0 isolatedTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨L, -, y, z, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem isolatedTest_simpl : ∃ f, (dropRule 0 isolatedTest).SImpl f := by
  open Queries in
    refine test_drop 0 ?_ ?_
  · unfold isolatedTest
    apply Queries.exCluster false
    apply Queries.exLeaf
    apply Queries.exLeaf
    let Γ := Queries.bind Queries.initial Queries.taxa
    let Δ := Queries.bind Γ (Queries.clusters false)
    exact Queries.isolated ((((Queries.here Queries.initial).up (Queries.clusters false)).up
      Queries.taxa).up Queries.taxa) ((Queries.here Δ).up Queries.taxa) (Queries.here _)
      (((Queries.clusterHere Γ false).up Queries.taxa).up Queries.taxa)
  · rintro I x ⟨L, -, y, z, h⟩
    have := Finset.card_le_univ ({x, y, z} : Finset (Fin I.m))
    rw [Finset.card_insert_of_notMem (by simp [h.xy, h.xz]), Finset.card_pair h.yz,
      Fintype.card_fin] at this
    omega

def isolatedRule : Rule := (dropRule 0 isolatedTest).union (dropRule 0 isolatedTest).exchange

theorem isolatedRule_both : isolatedRule.Sound ∧ ∃ f, isolatedRule.SImpl f := by
  obtain ⟨f, hf⟩ := isolatedTest_simpl
  exact ⟨isolatedTest_sound.union isolatedTest_sound.exchange, _, hf.union hf.exchange⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
