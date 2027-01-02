/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelReduced

/-!
# A singleton deletion along a path

Suppose that deleting a leaf `x` exposes a common cherry `a,b`. In the tree already
having this cherry, consider leaves met on the way from `x` to it. If three such leaves
are cut off in the other tree by two edges, deleting `x` saves one part. Indeed, a part
joining `x` to the cherry forces each of the three leaves to be a singleton. We can put
them in one part at the cost of splitting at most one other part.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x y z a b : X} {A B D K L R : Finset X} {P : Finset (Finset X)}
  {F : Finpartition (Finset.univ : Finset X)}

def OnRoute (T : UnrootedBinaryTree X) (x a b z : X) : Prop :=
  ∃ E ∈ edgeSplits T, insert z E ∈ edgeSplits T ∧ z ∉ E ∧ x ∈ E ∧
    a ∉ insert z E ∧ b ∉ insert z E

theorem OnRoute.small (h : OnRoute T x a b z) (hd : D ∈ edgeSplits T) (hz : z ∈ D)
    (hx : x ∉ D) (hy : y ∉ D) (he : y = a ∨ y = b) : D ⊆ {z} := by
  obtain ⟨E, hE, hE', h₁, h₂, h₃, h₄⟩ := h
  exact subset_of_between (fun _ _ => hE) (fun _ _ => hE') hd (Finset.subset_insert _ _)
    (fun _ hm hn => (Finset.mem_insert.mp hm).resolve_right hn) h₁
    (Finset.mem_insert_self _ _) hz h₂ hx (he.elim (fun e => e.symm ▸ h₃) (fun e => e.symm ▸ h₄)) hy

theorem OnRoute.avoids (h : OnRoute T x a b z) : z ∉ ({b, a, x} : Finset X) := by
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h₃ h₄ ⊢
  exact ⟨Ne.symm h₄.1, Ne.symm h₃.1, fun e => h₁ (e.symm ▸ h₂)⟩

theorem erased_family (hf : IsAgreementForest T T' F) (hn : {x} ∉ F.parts) :
    IsForestFamilyOff T T' x (F.parts.image (fun B => B.erase x)) := by
  rw [isAgreementForest_iff] at hf
  have sep : ∀ M ∈ F.parts.image (fun B => B.erase x), ∀ N ∈ F.parts.image (fun B => B.erase x),
      M ≠ N → Separates T M N ∧ Separates T' M N := by
    intro M hM N hN hne
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hN
    have h := hf.2 B hB D hD (fun e => hne (by rw [e]))
    exact ⟨h.1.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
      h.2.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩
  refine ⟨fun _ hM _ hN hne => separates_disjoint (sep _ hM _ hN hne).1, ?_, ?_, ?_, ?_, sep⟩
  · intro z hz
    obtain ⟨B, hb, h⟩ := F.exists_mem (Finset.mem_univ z)
    exact ⟨B.erase x, Finset.mem_image_of_mem _ hb, Finset.mem_erase.mpr ⟨hz, h⟩⟩
  · intro M hm
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.notMem_erase _ _
  · intro M hm
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hm
    by_contra h
    have eq : ∀ z ∈ B, z = x := fun z hz => by_contra fun he => h ⟨z, Finset.mem_erase.mpr ⟨he, hz⟩⟩
    obtain ⟨z, hz⟩ := F.nonempty_of_mem_parts hb
    have heq : B = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨eq z hz ▸ hz, eq⟩
    exact hn (heq ▸ hb)
  · intro M hm
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hm
    exact (quartetsAgree_iff_pairsAgree.mp (hf.1 B hb)).mono (Finset.erase_subset _ _)

theorem cut_saving_bound (hp : IsForestFamilyOff T T' x P) (hl : ChainCond T L)
    (hlk : Disjoint L K) (hrk : Disjoint R K) (hlr : Disjoint L R)
    (hcnt : 3 ≤ (P.filter (· ⊆ K)).card ∨
      (2 ≤ (P.filter (· ⊆ K)).card ∧ meeting P L ∩ meeting P R = ∅)) :
    (insert K (trims P L ∪ trims P R)).card + 1 ≤ P.card := by
  classical
  have crosses : ∀ B ∈ meeting P L ∩ meeting P R, B ∈ P ∧ Across L B := by
    intro B hB
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hB
    obtain ⟨hb, h₃⟩ := Finset.mem_filter.mp h₁
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp h₂).2
    rw [Finset.mem_inter] at hy
    exact ⟨hb, h₃, fun he => Finset.disjoint_right.mp hlr hy.2 (he hy.1)⟩
  have hi : (meeting P L ∩ meeting P R).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun B hb D hd => ?_
    obtain ⟨hB, h⟩ := crosses B hb
    obtain ⟨hD, h'⟩ := crosses D hd
    obtain ⟨v, hv⟩ := h.1
    obtain ⟨u, _, hu⟩ := Finset.not_subset.mp h.2
    by_contra he
    exact (hp.sep B hB D hD he).1.not_across (hl.mem (Finset.mem_inter.mp hv).2 hu) h h'
  have mono : ∀ {S}, Disjoint S K → meeting P S ⊆ P.filter (fun B => ¬ B ⊆ K) := by
    intro S hs B hb
    obtain ⟨hb, z, hz⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_inter] at hz
    exact Finset.mem_filter.mpr ⟨hb, fun h => Finset.disjoint_left.mp hs hz.2 (h hz.1)⟩
  have := Finset.card_le_card (Finset.union_subset (mono hlk) (mono hrk))
  have := Finset.card_union_add_card_inter (meeting P L) (meeting P R)
  have := Finset.card_filter_add_card_filter_not (s := P) (· ⊆ K)
  have hs : (trims P L).card ≤ (meeting P L).card := Finset.card_image_le
  have hr : (trims P R).card ≤ (meeting P R).card := Finset.card_image_le
  have := Finset.card_union_le (trims P L) (trims P R)
  have := Finset.card_insert_le K (trims P L ∪ trims P R)
  rcases hcnt with h | ⟨h, he⟩
  · omega
  · have hm := congrArg Finset.card he
    rw [Finset.card_empty] at hm
    omega

theorem cut_saving (hp : IsForestFamilyOff T T' x P) (hl : ChainCond T L)
    (hlk : Disjoint L K) (hrk : Disjoint R K) (hlr : Disjoint L R)
    (hsize : K.card = 3 ∨ K.card = 2 ∧ R = ∅) (hcnt : K.card ≤ (P.filter (· ⊆ K)).card) :
    (insert K (trims P L ∪ trims P R)).card + 1 ≤ P.card := by
  apply cut_saving_bound hp hl hlk hrk hlr
  rcases hsize with h | ⟨h, rfl⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, by simp [meeting]⟩

structure RouteTriple (T T' : UnrootedBinaryTree X) (x a b : X) (K L R : Finset X) : Prop where
  pair : EndPair T T' x a b
  size : K.card = 3 ∨ K.card = 2 ∧ R = ∅
  path : ∀ z ∈ K, OnRoute T' x a b z
  left : ChainCond T L
  right : ChainCond T R
  lk : Disjoint L K
  rk : Disjoint R K
  lr : Disjoint L R
  cover : ∀ z, z ∉ K → z ∈ L ∨ z ∈ R

theorem RouteTriple.singletons (h : RouteTriple T T' x a b K L R) (hf : IsAgreementForest T T' F)
    (hA : A ∈ F.parts) (hsub : A ⊆ {b, a, x}) (hx : x ∈ A) (hy : y ∈ A)
    (he : y = a ∨ y = b) (hz : z ∈ K) : {z} ∈ F.parts := by
  rw [isAgreementForest_iff] at hf
  have hp := h.path z hz
  obtain ⟨B, hb, hzB⟩ := F.exists_mem (Finset.mem_univ z)
  have hne : B ≠ A := fun e => hp.avoids (hsub (e ▸ hzB))
  obtain ⟨D, hd, hi, ho⟩ := (hf.2 B hb A hA hne).2
  have hh := hp.small hd (hi hzB) (Finset.mem_compl.mp (ho hx)) (Finset.mem_compl.mp (ho hy)) he
  exact Finset.Subset.antisymm (hi.trans hh) (Finset.singleton_subset_iff.mpr hzB) ▸ hb

theorem RouteTriple.separate (h : RouteTriple T T' x a b K L R) (hf : IsAgreementForest T T' F)
    (hA : A ∈ F.parts) (hsub : A ⊆ {b, a, x}) (hx : x ∈ A) (hy : y ∈ A)
    (he : y = a ∨ y = b) (hB : B ∈ F.parts) (hn : D.Nonempty) (hd : D ⊆ B.erase x)
    (hdis : Disjoint D K) : Separates T' D K := by
  rw [isAgreementForest_iff] at hf
  by_cases heq : B = A
  · subst B
    refine ⟨{a, b}, h.pair.pair, ?_, ?_⟩
    · intro z hz
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hd hz)
      have ht := hsub hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      tauto
    · intro z hz
      have ha := (h.path z hz).avoids
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      tauto
  obtain ⟨E, hE, hi, ho⟩ := (hf.2 B hB A hA heq).2
  have hs := (hd.trans (Finset.erase_subset _ _)).trans hi
  refine ⟨E, hE, hs, fun z hz => Finset.mem_compl.mpr fun hzE => ?_⟩
  have hh := (h.path z hz).small hE hzE (Finset.mem_compl.mp (ho hx))
    (Finset.mem_compl.mp (ho hy)) he
  obtain ⟨p, hp⟩ := hn
  exact Finset.disjoint_left.mp hdis hp ((Finset.mem_singleton.mp (hh (hs hp))).symm ▸ hz)

theorem RouteTriple.save (h : RouteTriple T T' x a b K L R) (hf : IsAgreementForest T T' F)
    (hA : A ∈ F.parts) (hsub : A ⊆ {b, a, x}) (hx : x ∈ A) (hy : y ∈ A)
    (he : y = a ∨ y = b) (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') :
    mafNumber U U' + 2 ≤ F.parts.card := by
  classical
  have hyx : y ≠ x := he.elim (fun e => e.symm ▸ h.pair.xa.symm) (fun e => e.symm ▸ h.pair.xb.symm)
  have hn : {x} ∉ F.parts := by
    intro hs
    have hne : A ≠ {x} := fun eq => hyx (Finset.mem_singleton.mp (eq ▸ hy))
    exact Finset.disjoint_left.mp (F.disjoint hA hs hne) hx (Finset.mem_singleton_self _)
  let Q := F.parts.image fun B => B.erase x
  have hp : IsForestFamilyOff T T' x Q := erased_family hf hn
  have hxk : x ∉ K := fun hh => (h.path _ hh).avoids (by simp)
  have hsize := h.size
  have hcnt : K.card ≤ (Q.filter (· ⊆ K)).card := by
    refine Finset.card_le_card_of_injOn (fun z => ({z} : Finset X)) ?_ ?_
    · intro z hz
      have hne : z ≠ x := fun e => hxk (e ▸ hz)
      have hsg := h.singletons hf hA hsub hx hy he hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨{z}, hsg, by simp [Ne.symm hne]⟩,
        Finset.singleton_subset_iff.mpr hz⟩
    · intro z _ w _ eq
      simpa using eq
  have hle := cut_saving hp h.left h.lk h.rk h.lr hsize hcnt
  have hq := (cut_family_of_sep hp.flip h.left h.right (Finset.card_pos.mp (by omega))
    (pairsAgree_of_card_le_three (show K.card ≤ 3 by omega)) h.lk h.rk h.lr.symm
    (fun z _ => h.cover z) hxk (by
      intro M hm D hD hdM hdis
      obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hm
      exact h.separate hf hA hsub hx hy he hb hD hdM hdis)).1.flip
  have hbound := mafNumber_le_cover_off hd hd' hq.disj hq.cover hq.agree hq.sep
  have hi : Q.card ≤ F.parts.card := Finset.card_image_le
  omega

theorem RouteTriple.maf_eq (h : RouteTriple T T' x a b K L R) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' + 1 := by
  refine le_antisymm (mafNumber_le_succ_of_deletesTo hd hd') ?_
  obtain ⟨F, hf, hc⟩ := optimal T T'
  obtain ⟨A, hA, hx⟩ := F.exists_mem (Finset.mem_univ x)
  suffices mafNumber U U' + 2 ≤ F.parts.card by omega
  by_cases hs : A ⊆ {b, a, x}
  · by_cases hsg : A ⊆ {x}
    · exact mafNumber_decrease_of_parts hd hd' hf (C := ∅)
        (pairsAgree_of_card_le_three (by simp)) (by simp)
        (by simpa using (show 1 ≤ (F.parts.filter (· ⊆ ({x} : Finset X))).card from
          Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hsg⟩⟩))
    obtain ⟨y, hy, hyx⟩ := Finset.not_subset.mp hsg
    have he := hs hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at he hyx
    exact h.save hf hA hs hx hy (by tauto) hd hd'
  · have h₀ : a ∉ K := fun hh => (h.path _ hh).avoids (by simp)
    have hxK : x ∉ insert a K := by
      have hx : x ∉ K := fun hh => (h.path _ hh).avoids (by simp)
      simp [hx, h.pair.xa]
    have h₁ := Finset.card_le_univ (insert x (insert a K))
    rw [Finset.card_insert_of_notMem hxK, Finset.card_insert_of_notMem h₀] at h₁
    have := h.size
    have := card_add_one_of_deletesTo hd.1
    exact h.pair.save hf hA hx hs hd hd' (by omega)

end WantedExt.Biology.TBRKernelWanted.Kernel
