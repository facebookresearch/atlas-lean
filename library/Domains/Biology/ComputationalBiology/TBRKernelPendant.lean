/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelChainSound

/-!
# Pendant chain reductions for maximum agreement forests

An agreement forest can be restricted to the complement of a set by trimming every part.
If a split in both restricted trees cuts off a common subtree, one part suffices for it.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {x : X} {e : Y ↪ X}
  {F : Finpartition (Finset.univ : Finset X)}

theorem mafNumber_le_cover_off (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U')
    {Q : Finset (Finset X)} (hdis : (Q : Set (Finset X)).PairwiseDisjoint id)
    (hcov : ∀ z, z ≠ x → ∃ A ∈ Q, z ∈ A) (hag : ∀ A ∈ Q, PairsAgree T T' A)
    (hsep : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Separates T A B ∧ Separates T' A B) :
    mafNumber U U' + 1 ≤ Q.card := by
  refine le_trans (b := (Q.image (pull e)).card) (IsForestFamily.mafNumber_succ_le ?_)
    Finset.card_image_le
  constructor
  · intro A hA B hB hne
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.disjoint_left.mpr fun _ hz hz' => Finset.disjoint_left.mp
      (show Disjoint C D from hdis hC hD (fun h => hne (congrArg _ h)))
      (mem_pull.mp hz) (mem_pull.mp hz')
  · intro y
    obtain ⟨A, hA, hy⟩ := hcov (e y) ((hd.1 _).mpr ⟨y, rfl⟩)
    exact ⟨_, Finset.mem_image_of_mem _ hA, mem_pull.mpr hy⟩
  · intro A hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA
    exact pairsAgree_pull hd hd' (hag D hD)
  · intro A hA B hB hne ha hb
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    have h := hsep C hC D hD (fun heq => hne (congrArg _ heq))
    rw [separates_deletesTo hd ha hb, separates_deletesTo hd' ha hb]
    exact ⟨h.1.mono (map_pull_subset e C) (map_pull_subset e D),
      h.2.mono (map_pull_subset e C) (map_pull_subset e D)⟩

/- Remove `x` and put all of `C` in a new part. If the original forest had two parts inside
`insert x C`, this saves at least one part. For empty `C` one such part suffices. -/
theorem mafNumber_decrease_of_parts (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U')
    (hf : IsAgreementForest T T' F) {C : Finset X} (hag : PairsAgree T T' C)
    (hs : ∀ D : Finset X, D.Nonempty → Disjoint D (insert x C) → C.Nonempty →
      Separates T C D ∧ Separates T' C D)
    (hcount : (if C.Nonempty then 2 else 1) ≤ (F.parts.filter (· ⊆ insert x C)).card) :
    mafNumber U U' + 2 ≤ F.parts.card := by
  classical
  let K := insert x C
  let B := F.parts.filter fun A => ¬ A ⊆ K
  let R := B.image fun A => A \ K
  let S : Finset (Finset X) := if C.Nonempty then {C} else ∅
  have memS : ∀ {A}, A ∈ S ↔ A = C ∧ C.Nonempty := by
    intro A
    by_cases h : C.Nonempty <;> simp [S, h]
  have memR : ∀ {A}, A ∈ R → ∃ D ∈ F.parts, A = D \ K ∧ A.Nonempty ∧ Disjoint A K := by
    intro A hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hD, h⟩ := Finset.mem_filter.mp hD
    exact ⟨D, hD, rfl, Finset.sdiff_nonempty.mpr h, Finset.sdiff_disjoint⟩
  have hcard : (S ∪ R).card + 1 ≤ F.parts.card := by
    have h₀ : R.card ≤ B.card := Finset.card_image_le
    have h₁ : (F.parts.filter (· ⊆ insert x C)).card + B.card = F.parts.card :=
      Finset.card_filter_add_card_filter_not _
    have h₂ := Finset.card_union_le S R
    have h₃ : S.card + 1 = (if C.Nonempty then 2 else 1) := by
      by_cases h : C.Nonempty <;> simp [S, h]
    omega
  rw [isAgreementForest_iff] at hf
  suffices mafNumber U U' + 1 ≤ (S ∪ R).card by omega
  apply mafNumber_le_cover_off hd hd'
  · intro A hA D hD hne
    change Disjoint A D
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hD with hD | hD
    · exact (hne ((memS.mp hA).1.trans (memS.mp hD).1.symm)).elim
    · rw [(memS.mp hA).1]
      obtain ⟨_, _, _, _, hdK⟩ := memR hD
      exact hdK.symm.mono_left (Finset.subset_insert _ _)
    · rw [(memS.mp hD).1]
      obtain ⟨_, _, _, _, haK⟩ := memR hA
      exact haK.mono_right (Finset.subset_insert _ _)
    · obtain ⟨M, hM, rfl, -⟩ := memR hA
      obtain ⟨N, hN, rfl, -⟩ := memR hD
      exact (F.disjoint hM hN (fun h => hne (by rw [h]))).mono Finset.sdiff_subset
        Finset.sdiff_subset
  · intro z hz
    by_cases h : z ∈ C
    · exact ⟨C, Finset.mem_union_left _ (memS.mpr ⟨rfl, z, h⟩), h⟩
    obtain ⟨A, hA, hm⟩ := F.exists_mem (Finset.mem_univ z)
    have hzK : z ∉ K := by simp [K, hz, h]
    have hb : A ∈ B := Finset.mem_filter.mpr ⟨hA, fun he => hzK (he hm)⟩
    exact ⟨A \ K, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb),
      Finset.mem_sdiff.mpr ⟨hm, hzK⟩⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · rwa [(memS.mp hA).1]
    · obtain ⟨M, hM, rfl, -⟩ := memR hA
      exact (quartetsAgree_iff_pairsAgree.mp (hf.1 M hM)).mono Finset.sdiff_subset
  · intro A hA D hD hne
    rcases Finset.mem_union.mp hA with hA | hA <;> rcases Finset.mem_union.mp hD with hD | hD
    · exact (hne ((memS.mp hA).1.trans (memS.mp hD).1.symm)).elim
    · obtain ⟨rfl, hc⟩ := memS.mp hA
      obtain ⟨_, _, _, hn, hdK⟩ := memR hD
      exact hs D hn hdK hc
    · obtain ⟨rfl, hc⟩ := memS.mp hD
      obtain ⟨_, _, _, hn, haK⟩ := memR hA
      obtain ⟨h, h'⟩ := hs A hn haK hc
      exact ⟨h.symm, h'.symm⟩
    · obtain ⟨M, hM, rfl, -⟩ := memR hA
      obtain ⟨N, hN, rfl, -⟩ := memR hD
      have h := hf.2 M hM N hN (fun e => hne (by rw [e]))
      exact ⟨h.1.mono Finset.sdiff_subset Finset.sdiff_subset,
        h.2.mono Finset.sdiff_subset Finset.sdiff_subset⟩

/- A three-taxon pendant chain in one tree, extended to a four-taxon pendant chain by `x`
in the other tree, at the cherry end. -/
structure Pendant31 (T T' : UnrootedBinaryTree X) (a b c x : X) : Prop where
  nodup : [x, a, b, c].Nodup
  pair : {b, a} ∈ edgeSplits T
  triple : {c, b, a} ∈ edgeSplits T
  pair' : {a, x} ∈ edgeSplits T'
  triple' : {b, a, x} ∈ edgeSplits T'
  four' : ChainCond T' {c, b, a, x}

theorem PairsAgree.not_four {A C D : Finset X} (ha : PairsAgree T T' A)
    (hC : C ∈ edgeSplits T) (hD : D ∈ edgeSplits T') {p q r s : X}
    (hp : p ∈ C) (hp' : p ∈ D) (hq : q ∈ C) (hq' : q ∉ D) (hr : r ∉ C) (hr' : r ∈ D)
    (hs : s ∉ C) (hs' : s ∉ D) (hpA : p ∈ A) (hqA : q ∈ A) (hrA : r ∈ A) (hsA : s ∈ A) :
    False := by
  have hsep : Separates T (A ∩ D) (A \ D) := separates_of_agree ha Finset.inter_subset_left
    Finset.sdiff_subset (Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2)
    ⟨p, Finset.mem_inter.mpr ⟨hpA, hp'⟩⟩ ⟨q, Finset.mem_sdiff.mpr ⟨hqA, hq'⟩⟩
    ⟨D, hD, Finset.inter_subset_right, fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2⟩
  obtain ⟨S, hS, hi, ho⟩ := hsep
  exact Kernel.not_four hC hS hp (hi (Finset.mem_inter.mpr ⟨hpA, hp'⟩)) hq
    (Finset.mem_compl.mp (ho (Finset.mem_sdiff.mpr ⟨hqA, hq'⟩))) hr
    (hi (Finset.mem_inter.mpr ⟨hrA, hr'⟩)) hs
    (Finset.mem_compl.mp (ho (Finset.mem_sdiff.mpr ⟨hsA, hs'⟩)))

theorem Pendant31.maf_eq {a b c : X} (h : Pendant31 T T' a b c x)
    (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') :
    mafNumber T T' = mafNumber U U' + 1 := by
  classical
  refine le_antisymm (mafNumber_le_succ_of_deletesTo hd hd') ?_
  obtain ⟨F, hf, hcard⟩ := optimal T T'
  suffices mafNumber U U' + 2 ≤ F.parts.card by omega
  obtain ⟨A, hA, hx⟩ := F.exists_mem (Finset.mem_univ x)
  by_cases hsingle : A ⊆ {x}
  · refine mafNumber_decrease_of_parts hd hd' hf (C := ∅)
      (pairsAgree_of_card_le_three (by simp)) (by simp) ?_
    simp only [Finset.not_nonempty_empty, ↓reduceIte, Nat.one_le_iff_ne_zero,
      Finset.card_ne_zero]
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hsingle⟩⟩
  let C : Finset X := {c, b, a}
  let K := insert x C
  have heq : K = {c, b, a, x} := by ext; simp [K, C]; tauto
  have hs : ∀ D : Finset X, D.Nonempty → Disjoint D K → C.Nonempty →
      Separates T C D ∧ Separates T' C D := by
    intro D hn hdis hc
    obtain ⟨y, hy⟩ := hn
    have hout : D ⊆ Kᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hz)
    have hk : ChainCond T' K := heq.symm ▸ h.four'
    exact ⟨⟨C, h.triple, le_rfl, fun _ hz => Finset.mem_compl.mpr fun h' =>
      Finset.disjoint_left.mp hdis hz (Finset.mem_insert_of_mem h')⟩,
      ⟨K, hk.mem (Finset.mem_insert_self x C) (Finset.mem_compl.mp (hout hy)),
        Finset.subset_insert _ _, hout⟩⟩
  refine mafNumber_decrease_of_parts hd hd' hf (C := C)
    (pairsAgree_of_card_le_three Finset.card_le_three) hs ?_
  simp only [show C.Nonempty from ⟨c, by simp [C]⟩, ↓reduceIte]
  rw [isAgreementForest_iff] at hf
  have ha := quartetsAgree_iff_pairsAgree.mp (hf.1 A hA)
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hxa, hxb, hxc⟩, ⟨hab, hac⟩, hbc, -⟩ := hnd
  have hxC : x ∉ C := by simp [C, hxa, hxb, hxc]
  have haC : a ∈ C := by simp [C]
  have hbC : b ∈ C := by simp [C]
  have hcC : c ∈ C := by simp [C]
  have hb' : b ∉ ({a, x} : Finset X) := by simp [Ne.symm hab, Ne.symm hxb]
  have hc' : c ∉ ({b, a, x} : Finset X) := by simp [Ne.symm hbc, Ne.symm hac, Ne.symm hxc]
  have hx' : x ∈ ({a, x} : Finset X) := by simp
  have hsub : ({a, x} : Finset X) ⊆ {b, a, x} := Finset.subset_insert _ _
  have hsub' : ({b, a, x} : Finset X) ⊆ K := heq.symm ▸ Finset.subset_insert _ _
  by_cases hAK : A ⊆ K
  · have hCA : ¬ C ⊆ A := fun hCA => ha.not_four h.pair h.pair' (p := a) (by simp) (by simp)
      (q := b) (by simp) hb' (r := x) (by simp [hxa, hxb]) hx'
      (s := c) (by simp [Ne.symm hbc, Ne.symm hac]) (fun he => hc' (hsub he))
      (hCA haC) (hCA hbC) hx (hCA hcC)
    obtain ⟨v, hv, hvA⟩ := Finset.not_subset.mp hCA
    obtain ⟨B, hB, hvB⟩ := F.exists_mem (Finset.mem_univ v)
    have hne : A ≠ B := fun h => hvA (h.symm ▸ hvB)
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.mp hsingle
    have huC : u ∈ C := (Finset.mem_insert.mp (hAK hu)).resolve_left
      (fun he => hu' (Finset.mem_singleton.mpr he))
    obtain ⟨S, hS, hi, ho⟩ := (hf.2 A hA B hB hne).1
    have hBK : B ⊆ K := by
      intro y hy
      apply Finset.mem_insert_of_mem
      by_contra hyC
      exact not_four hS h.triple (hi hu) huC (hi hx) hxC (Finset.mem_compl.mp (ho hvB)) hv
        (Finset.mem_compl.mp (ho hy)) hyC
    exact Finset.one_lt_card_iff.mpr ⟨A, B, Finset.mem_filter.mpr ⟨hA, hAK⟩,
      Finset.mem_filter.mpr ⟨hB, hBK⟩, hne⟩
  obtain ⟨y, hy, hyK⟩ := Finset.not_subset.mp hAK
  have hyC : y ∉ C := fun h => hyK (Finset.mem_insert_of_mem h)
  have hy3 : y ∉ ({b, a, x} : Finset X) := fun he => hyK (hsub' he)
  have hy2 : y ∉ ({a, x} : Finset X) := fun he => hy3 (hsub he)
  have ha' : a ∈ ({a, x} : Finset X) := by simp
  have hna : a ∈ A → b ∉ A := fun h₁ h₂ =>
    ha.not_four h.triple h.pair' haC ha' hbC hb' hxC hx' hyC hy2 h₁ h₂ hx hy
  have hnb : a ∈ A → c ∉ A := fun h₁ h₂ =>
    ha.not_four h.triple h.pair' haC ha' hcC (fun he => hc' (hsub he)) hxC hx' hyC hy2 h₁ h₂ hx hy
  have hnc : b ∈ A → c ∉ A := fun h₁ h₂ =>
    ha.not_four h.triple h.triple' hbC (by simp) hcC hc' hxC (hsub hx') hyC hy3 h₁ h₂ hx hy
  have single : ∀ {z : X} {P : Finset X}, ChainCond T' P → ChainCond T' (insert z P) →
      z ∉ P → x ∈ P → y ∉ insert z P → z ∉ A → {z} ∈ F.parts := by
    intro z P hp hq hzp hxp hyq hz
    obtain ⟨B, hB, hzB⟩ := F.exists_mem (Finset.mem_univ z)
    have hne : B ≠ A := fun h => hz (h ▸ hzB)
    have hBz := between_part (hf.2 B hB A hA hne).2 hp hq (Finset.subset_insert _ _)
      (fun _ hv hv' => (Finset.mem_insert.mp hv).resolve_right hv') hzp
      (Finset.mem_insert_self _ _) hzB hx hxp hy hyq
    rwa [← Finset.Subset.antisymm hBz (Finset.singleton_subset_iff.mpr hzB)]
  have sa : a ∉ A → {a} ∈ F.parts := single (fun _ _ => singleton_mem_edgeSplits T' x)
    (fun _ _ => h.pair') (by simp [Ne.symm hxa]) (by simp) hy2
  have sb : b ∉ A → {b} ∈ F.parts := single (fun _ _ => h.pair') (fun _ _ => h.triple')
    hb' hx' hy3
  have sc : c ∉ A → {c} ∈ F.parts := single (fun _ _ => h.triple') h.four' hc' (hsub hx')
    (fun he => hyK (heq.symm ▸ he))
  have two : ∀ {u v}, u ∈ C → v ∈ C → u ≠ v → {u} ∈ F.parts → {v} ∈ F.parts →
      2 ≤ (F.parts.filter (· ⊆ K)).card := fun {u v} hu hv huv hU hV => Finset.one_lt_card_iff.mpr
    ⟨{u}, {v},
      Finset.mem_filter.mpr ⟨hU, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hu)⟩,
      Finset.mem_filter.mpr ⟨hV, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hv)⟩,
      fun he => huv (Finset.singleton_inj.mp he)⟩
  by_cases h₁ : a ∈ A
  · exact two hbC hcC hbc (sb (hna h₁)) (sc (hnb h₁))
  by_cases h₂ : b ∈ A
  · exact two haC hcC hac (sa h₁) (sc (hnc h₂))
  exact two haC hbC hab (sa h₁) (sb h₂)

end WantedExt.Biology.TBRKernelWanted.Kernel
