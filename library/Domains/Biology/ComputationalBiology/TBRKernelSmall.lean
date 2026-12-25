/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelGuard
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The small distances in the TBR kernel

If two trees admit an agreement forest with at most two parts, each part is a common
split or the entire set. A common split on which the trees agree has at most five leaves
in the absence of common cherries and common four-taxon chains.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D : Finset X}

theorem split_children (hs : A ∈ edgeSplits T) (hn : 1 < A.card) :
    ∃ B ∈ edgeSplits T, ∃ D ∈ edgeSplits T, Disjoint B D ∧ B ∪ D = A := by
  obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits hs
  rw [← splitSet_eq_edgeSplits T z, splitSet, Finset.mem_union, Finset.mem_image] at hs
  have ha : A ∈ clusterSet T z := by
    rcases hs with h | ⟨E, he, rfl⟩
    · exact h
    · rw [compl_compl] at hz
      exact absurd hz (notMem_of_mem_clusterSet T z he)
  obtain ⟨B, hb, D, hd, hbd, hu⟩ := (isBinaryHierarchy_clusterSet T z).2.2.2.2 A ha hn
  rw [← splitSet_eq_edgeSplits T z, splitSet]
  exact ⟨B, Finset.mem_union_left _ hb, D, Finset.mem_union_left _ hd, hbd, hu⟩

theorem split_cherry (hs : A ∈ edgeSplits T) (hn : 1 < A.card) :
    ∃ x y : X, x ≠ y ∧ {x, y} ∈ edgeSplits T ∧ {x, y} ⊆ A := by
  classical
  let F := (edgeSplits T).filter fun D => D ⊆ A ∧ 1 < D.card
  obtain ⟨C, hc, hmin⟩ := F.exists_min_image Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨hs, le_rfl, hn⟩⟩
  obtain ⟨hcs, hca, hcn⟩ := Finset.mem_filter.mp hc
  obtain ⟨B, hb, D, hd, hbd, hu⟩ := split_children hcs hcn
  have hcard : C.card = B.card + D.card := by rw [← hu, Finset.card_union_of_disjoint hbd]
  have hbn := (nonempty_of_mem_edgeSplits hb).card_pos
  have hdn := (nonempty_of_mem_edgeSplits hd).card_pos
  have small : ∀ E ∈ edgeSplits T, E ⊆ C → E.card < C.card → E.card ≤ 1 := by
    intro E he hsub hlt
    exact le_of_not_gt fun h => hlt.not_ge (hmin E (Finset.mem_filter.mpr ⟨he, hsub.trans hca, h⟩))
  have h₁ := small B hb (hu ▸ Finset.subset_union_left) (by omega)
  have h₂ := small D hd (hu ▸ Finset.subset_union_right) (by omega)
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (show C.card = 2 by omega)
  exact ⟨x, y, hxy, heq ▸ hcs, heq ▸ hca⟩

theorem split_or_reverse (hc : C ∈ edgeSplits T) (hag : PairsAgree T' T C)
    (ha : A ∈ edgeSplits T') (hac : A ⊂ C) : A ∈ edgeSplits T ∨ C \ A ∈ edgeSplits T := by
  have hn := nonempty_of_mem_edgeSplits ha
  have hm := Finset.sdiff_nonempty.mpr hac.2
  have hsep : Separates T' A (C \ A) := ⟨A, ha, le_rfl,
    fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2⟩
  obtain ⟨S, hs, hi, ho⟩ := separates_of_agree hag.symm hac.1 Finset.sdiff_subset
    Finset.sdiff_disjoint.symm hn hm hsep
  obtain ⟨a, h₁⟩ := hn
  obtain ⟨b, h₂⟩ := hm
  by_cases h : S ⊆ C
  · have hsa : S ⊆ A := by
      intro z hz
      by_contra hn
      exact Finset.mem_compl.mp (ho (Finset.mem_sdiff.mpr ⟨h hz, hn⟩)) hz
    exact Or.inl (Finset.Subset.antisymm hsa hi ▸ hs)
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp h
  have ho' : Sᶜ ⊆ C \ A := by
    intro z hz
    have hzs := Finset.mem_compl.mp hz
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => hzs (hi h)⟩
    by_contra hzc
    exact not_four hs hc (hi h₁) (hac.1 h₁) hv hv' (Finset.mem_compl.mp (ho h₂))
      (Finset.mem_sdiff.mp h₂).1 hzs hzc
  exact Or.inr (Finset.Subset.antisymm ho' ho ▸ compl_mem_edgeSplits hs)

def NoCherry (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ x y : X, x ≠ y → {x, y} ∈ edgeSplits T → {x, y} ∉ edgeSplits T'

def NoChain (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ (a b c d : X) (L L' : Finset X), IsChain T L [a, b, c, d] → ¬ IsChain T' L' [a, b, c, d]

theorem no_common_subcluster (hc : C ∈ edgeSplits T') (hag : PairsAgree T T' C)
    (hn : NoCherry T T') (ha : A ∈ edgeSplits T) (hac : A ⊂ C) (hnA : 1 < A.card) :
    A ∉ edgeSplits T' := by
  intro ha'
  obtain ⟨x, y, hxy, hs, hsub⟩ := split_cherry ha hnA
  have hlt : ({x,y} : Finset X) ⊂ C := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub.trans hac.1, fun h => hac.2 (h ▸ hsub)⟩
  have hr := (split_or_reverse hc hag hs hlt).resolve_left (hn x y hxy hs)
  by_cases h : A ⊆ {x, y}
  · exact hn x y hxy hs (Finset.Subset.antisymm h hsub ▸ ha')
  obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp h
  obtain ⟨u, hu, hu'⟩ := Finset.exists_of_ssubset hac
  obtain ⟨v, hv⟩ := compl_nonempty_of_mem_edgeSplits hc
  have hx : x ∈ ({x, y} : Finset X) := by simp
  exact not_four ha' hr hz (Finset.mem_sdiff.mpr ⟨hac.1 hz, hz'⟩) (hsub hx)
    (fun he => (Finset.mem_sdiff.mp he).2 hx) hu'
    (Finset.mem_sdiff.mpr ⟨hu, fun he => hu' (hsub he)⟩)
    (fun he => Finset.mem_compl.mp hv (hac.1 he))
    (fun he => Finset.mem_compl.mp hv (Finset.mem_sdiff.mp he).1)

/- With no common cherry, the restrictions give opposite orientations to every nontrivial
proper subcluster of a common agreed split. -/
theorem reverse_cluster (hc : C ∈ edgeSplits T') (hag : PairsAgree T T' C)
    (hn : NoCherry T T') (ha : A ∈ edgeSplits T) (hac : A ⊂ C) (hnA : 1 < A.card) :
    C \ A ∈ edgeSplits T' :=
  (split_or_reverse hc hag ha hac).resolve_left (no_common_subcluster hc hag hn ha hac hnA)

/- Every inner split below a common agreed split has a leaf child. -/
theorem peel_leaf (hc : C ∈ edgeSplits T') (hag : PairsAgree T T' C) (hn : NoCherry T T')
    (ha : A ∈ edgeSplits T) (hac : A ⊆ C) (hA : 2 < A.card) :
    ∃ x ∈ A, A.erase x ∈ edgeSplits T ∧ C \ A.erase x ∈ edgeSplits T' := by
  obtain ⟨B, hb, D, hd, hbd, hu⟩ := split_children ha (by omega)
  have hbn := nonempty_of_mem_edgeSplits hb
  have hdn := nonempty_of_mem_edgeSplits hd
  have hba : B ⊆ A := hu ▸ Finset.subset_union_left
  have hda : D ⊆ A := hu ▸ Finset.subset_union_right
  have small : B.card = 1 ∨ D.card = 1 := by
    by_contra! h
    obtain ⟨b, h₁⟩ := hbn
    obtain ⟨d, h₂⟩ := hdn
    have hb' := reverse_cluster hc hag hn hb ⟨hba.trans hac,
      fun he => Finset.disjoint_left.mp hbd (he (hac (hda h₂))) h₂⟩
      (by have := Finset.card_pos.mpr ⟨b, h₁⟩; omega)
    have hd' := reverse_cluster hc hag hn hd ⟨hda.trans hac,
      fun he => Finset.disjoint_left.mp hbd h₁ (he (hac (hba h₁)))⟩
      (by have := Finset.card_pos.mpr ⟨d, h₂⟩; omega)
    by_cases hca : C ⊆ A
    · have he : C \ B = D := by
        rw [Finset.Subset.antisymm hca hac, ← hu]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, Finset.disjoint_right.mp hbd h⟩⟩
      rw [he] at hb'
      exact no_common_subcluster hc hag hn hd ⟨hda.trans hac,
        fun he' => Finset.disjoint_left.mp hbd h₁ (he' (hac (hba h₁)))⟩
        (by have := Finset.card_pos.mpr ⟨d, h₂⟩; omega) hb'
    obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hca
    obtain ⟨v, hv⟩ := compl_nonempty_of_mem_edgeSplits hc
    exact not_four hb' hd' (Finset.mem_sdiff.mpr ⟨hz, fun he => hz' (hba he)⟩)
      (Finset.mem_sdiff.mpr ⟨hz, fun he => hz' (hda he)⟩)
      (Finset.mem_sdiff.mpr ⟨hac (hda h₂), Finset.disjoint_right.mp hbd h₂⟩)
      (fun he => (Finset.mem_sdiff.mp he).2 h₂) (fun he => (Finset.mem_sdiff.mp he).2 h₁)
      (Finset.mem_sdiff.mpr ⟨hac (hba h₁), Finset.disjoint_left.mp hbd h₁⟩)
      (fun he => Finset.mem_compl.mp hv (Finset.mem_sdiff.mp he).1)
      (fun he => Finset.mem_compl.mp hv (Finset.mem_sdiff.mp he).1)
  have step : ∀ {B D : Finset X}, B.card = 1 → D ∈ edgeSplits T → Disjoint B D → B ∪ D = A →
      ∃ x ∈ A, A.erase x ∈ edgeSplits T ∧ C \ A.erase x ∈ edgeSplits T' := by
    intro E G he hg heg hu'
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp he
    have hx : x ∈ A := hu' ▸ Finset.mem_union_left _ (Finset.mem_singleton_self x)
    have hd : A.erase x = G := by
      rw [← hu', Finset.singleton_union,
        Finset.erase_insert (Finset.disjoint_singleton_left.mp heg)]
    have hlt : A.erase x ⊂ C := ⟨Finset.erase_subset _ _ |>.trans hac,
      fun h => Finset.notMem_erase x A (h (hac hx))⟩
    exact ⟨x, hx, hd.symm ▸ hg, reverse_cluster hc hag hn (hd.symm ▸ hg) hlt
      (by rw [Finset.card_erase_of_mem hx]; omega)⟩
  exact small.elim (fun h => step h hd hbd hu) (fun h => step h hb hbd.symm
    ((Finset.union_comm _ _).trans hu))

theorem agreed_split_bound (hc : C ∈ edgeSplits T) (hc' : C ∈ edgeSplits T')
    (hag : PairsAgree T T' C) (hn : NoCherry T T') (hn' : NoChain T T') : C.card ≤ 5 := by
  by_contra! hbig
  obtain ⟨a, ha, h₁, g₁⟩ := peel_leaf hc' hag hn hc le_rfl (by omega)
  have ca := Finset.card_erase_of_mem ha
  obtain ⟨b, hb, h₂, g₂⟩ := peel_leaf hc' hag hn h₁ (Finset.erase_subset _ _) (by omega)
  have cb := Finset.card_erase_of_mem hb
  have hbc := (Finset.erase_subset b (C.erase a)).trans (Finset.erase_subset _ _)
  obtain ⟨c, hc₀, h₃, g₃⟩ := peel_leaf hc' hag hn h₂ hbc (by omega)
  have cc := Finset.card_erase_of_mem hc₀
  obtain ⟨d, hd, h₄, g₄⟩ := peel_leaf hc' hag hn h₃ ((Finset.erase_subset _ _).trans hbc)
    (by omega)
  have hnd : [a, b, c, d].Nodup := by
    simp only [Finset.mem_erase, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, or_false, and_true, not_or] at hb hc₀ hd ⊢
    grind
  have hcm : c ∈ C := hbc hc₀
  have hdm : d ∈ C := hbc (Finset.mem_of_mem_erase hd)
  have hbm := Finset.mem_of_mem_erase hb
  have he : ∀ (D : Finset X) (z : X), (D.erase z)ᶜ = insert z Dᶜ := by
    intro D z; ext w; simp
  have hdif : ∀ (D : Finset X) (z : X), z ∈ C → C \ D.erase z = insert z (C \ D) := by
    intro D z hz
    ext w
    by_cases h : w = z <;> simp [h, hz]
  have e₁ := compl_mem_edgeSplits h₁
  have e₂ := compl_mem_edgeSplits h₂
  have e₃ := compl_mem_edgeSplits h₃
  have e₄ := compl_mem_edgeSplits h₄
  simp only [he] at e₁ e₂ e₃ e₄
  simp only [hdif _ a ha, hdif _ b hbm, hdif _ c hcm, hdif _ d hdm, sdiff_self] at g₁ g₂ g₃ g₄
  apply hn' a b c d Cᶜ ∅
  · exact (isChain_four_iff _ _ _ _ _ _).mpr ⟨hnd, by simpa, by simpa, by simpa, by simpa,
      fun _ _ => compl_mem_edgeSplits hc, fun _ _ => e₁, fun _ _ => e₂, fun _ _ => e₃,
      fun _ _ => e₄⟩
  · exact (isChain_four_iff _ _ _ _ _ _).mpr ⟨hnd, by simp, by simp, by simp, by simp,
      fun h => (Finset.not_nonempty_empty h).elim, fun _ _ => g₁, fun _ _ => g₂, fun _ _ => g₃,
      fun _ _ => g₄⟩

theorem split_of_cover_sep (he : A ∪ B = Finset.univ) (hs : Separates T A B) :
    A ∈ edgeSplits T := by
  obtain ⟨D, hd, hi, ho⟩ := hs
  have heq : D ⊆ A := by
    intro z hz
    have hu : z ∈ A ∪ B := he.symm ▸ Finset.mem_univ z
    exact (Finset.mem_union.mp hu).resolve_right fun h => Finset.mem_compl.mp (ho h) hz
  rwa [Finset.Subset.antisymm hi heq]

theorem small_maf_bound (hm : mafNumber T T' ≤ 1) (hn : NoCherry T T')
    (hn' : NoChain T T') : Fintype.card X ≤ 10 := by
  obtain ⟨F, hf, hc⟩ := optimal T T'
  rw [isAgreementForest_iff] at hf
  by_cases he : F.parts.card = 2
  · obtain ⟨A, B, hne, he⟩ := Finset.card_eq_two.mp he
    have ha : A ∈ F.parts := by simp [he]
    have hb : B ∈ F.parts := by simp [he]
    have hu : A ∪ B = Finset.univ := by
      refine Finset.eq_univ_of_forall fun z => ?_
      obtain ⟨D, hd, hz⟩ := F.exists_mem (Finset.mem_univ z)
      simp only [he, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_union_left _ hz
      · exact Finset.mem_union_right _ hz
    have hu' := (Finset.union_comm B A).trans hu
    obtain ⟨hs, hs'⟩ := hf.2 A ha B hb hne
    have hA := agreed_split_bound (split_of_cover_sep hu hs) (split_of_cover_sep hu hs')
      (quartetsAgree_iff_pairsAgree.mp (hf.1 A ha)) hn hn'
    have hB := agreed_split_bound (split_of_cover_sep hu' hs.symm) (split_of_cover_sep hu' hs'.symm)
      (quartetsAgree_iff_pairsAgree.mp (hf.1 B hb)) hn hn'
    have := Finset.card_union_le A B
    rw [hu, Finset.card_univ] at this
    omega
  obtain ⟨A, h⟩ := Finset.card_eq_one.mp (show F.parts.card = 1 by omega)
  have hall : A = Finset.univ := by
    refine Finset.eq_univ_of_forall fun z => ?_
    obtain ⟨B, hb, hz⟩ := F.exists_mem (Finset.mem_univ z)
    rwa [Finset.mem_singleton.mp (show B ∈ ({A} : Finset (Finset X)) by rwa [← h])] at hz
  subst A
  have ha := quartetsAgree_iff_pairsAgree.mp (hf.1 _ (by rw [h]; exact Finset.mem_singleton_self _))
  obtain ⟨a⟩ := nonempty_taxa T
  have hca := agreed_split_bound (compl_mem_edgeSplits (singleton_mem_edgeSplits T a))
    (compl_mem_edgeSplits (singleton_mem_edgeSplits T' a)) (ha.mono (Finset.subset_univ _)) hn hn'
  rw [Finset.card_compl, Finset.card_singleton] at hca
  omega

theorem exists_smaller (I : AbsInst) (hm : 3 ≤ I.m) (x : Fin I.m) :
    ∃ J : AbsInst, J.k = I.k ∧ ∃ e : Fin J.m ↪ Fin I.m,
      DeletesTo I.T x e J.T ∧ DeletesTo I.T' x e J.T' := by
  obtain ⟨m, T, T', k⟩ := I
  cases m with
  | zero => exact Fin.elim0 x
  | succ n =>
    have hx : ∀ z, z ≠ x ↔ ∃ y, x.succAboveEmb y = z := fun z => by
      simp only [Fin.coe_succAboveEmb, Fin.exists_succAbove_eq_iff]
    have hn : 2 ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin] at *; omega
    obtain ⟨U, hu⟩ := exists_deletesTo T hx hn
    obtain ⟨U', hu'⟩ := exists_deletesTo T' hx hn
    exact ⟨⟨n, U, U', k⟩, rfl, x.succAboveEmb, hu, hu'⟩

theorem no_basic_rules {I : AbsInst} (hm : 3 ≤ I.m)
    (hi : ∀ J, ¬ (cherryRule.union chainRule) I J) : NoCherry I.T I.T' ∧ NoChain I.T I.T' := by
  constructor
  · intro x y hxy h h'
    obtain ⟨J, hk, e, hd, hd'⟩ := exists_smaller I hm x
    exact hi J (Or.inl ⟨hk, x, y, hxy, h, h', e, hd, hd'⟩)
  · intro a b c x L L' h h'
    obtain ⟨J, hk, e, hd, hd'⟩ := exists_smaller I hm x
    exact hi J (Or.inr ⟨hk, a, b, c, x, L, L', h, h', e, hd, hd'⟩)

theorem small_irreducible_bound (I : AbsInst) (hi : ∀ J, ¬ (cherryRule.union chainRule) I J)
    (hm : mafNumber I.T I.T' ≤ 1) : I.m ≤ 10 := by
  by_cases h : 3 ≤ I.m
  · obtain ⟨ha, hb⟩ := no_basic_rules h hi
    simpa using small_maf_bound hm ha hb
  · omega

end WantedExt.Biology.TBRKernelWanted.Kernel
