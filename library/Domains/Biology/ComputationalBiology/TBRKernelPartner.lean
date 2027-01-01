/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCappedPair

/-!
# Recovering a singleton after a deletion

If deleting `x` exposes a common cherry and an optimal part joins `x` to the cherry,
the other leaf `d` next to `x` is a singleton. To save a part it suffices to find a
partner for `d` in the forest with `x` erased.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x d a b y : X} {P : Finset (Finset X)} {A M N : Finset X}
  {F : Finpartition (Finset.univ : Finset X)}

theorem IsForestFamilyOff.merge (hp : IsForestFamilyOff T T' x P) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') (hs : {d} ∈ P) (ha : A ∈ P) (hna : d ∉ A)
    (hag : PairsAgree T T' (insert d A))
    (hsep : ∀ D ∈ P, D ≠ A → D ≠ {d} → Separates T (insert d A) D ∧ Separates T' (insert d A) D) :
    mafNumber U U' + 2 ≤ P.card := by
  classical
  let Q := insert (insert d A) (P \ {A, {d}})
  have mem : ∀ {D}, D ∈ Q ↔ D = insert d A ∨ D ∈ P ∧ D ≠ A ∧ D ≠ {d} := by simp [Q]
  have hne : A ≠ {d} := fun h => hna (by simp [h])
  have hsub : ({A, {d}} : Finset (Finset X)) ⊆ P := by simp [Finset.insert_subset_iff, ha, hs]
  have c := Finset.card_le_card hsub
  have hc := Finset.card_insert_le (insert d A) (P \ {A, {d}})
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne] at hc
  rw [Finset.card_pair hne] at c
  have hq : Q.card + 1 ≤ P.card := by unfold Q; omega
  have sep : ∀ B ∈ Q, ∀ D ∈ Q, B ≠ D → Separates T B D ∧ Separates T' B D := by
    intro B hb D hD hne
    rcases mem.mp hb with rfl | ⟨hb,h₁,h₂⟩ <;> rcases mem.mp hD with rfl | ⟨hD,h₃,h₄⟩
    · exact (hne rfl).elim
    · exact hsep _ hD h₃ h₄
    · exact (hsep _ hb h₁ h₂).imp Separates.symm Separates.symm
    · exact hp.sep _ hb _ hD hne
  suffices mafNumber U U' + 1 ≤ Q.card by omega
  refine mafNumber_le_cover_off hd hd' (fun B hb D hD hne => separates_disjoint
    (sep _ hb _ hD hne).1) ?_ (fun D hD => (mem.mp hD).elim (fun he => he.symm ▸ hag)
      (fun h => hp.agree D h.1)) sep
  intro z hz
  obtain ⟨D,hD,hm⟩ := hp.cover z hz
  by_cases h : D = A ∨ D = {d}
  · refine ⟨_, mem.mpr (.inl rfl), ?_⟩
    rcases h with rfl | rfl
    · exact Finset.mem_insert_of_mem hm
    · simp [Finset.mem_singleton.mp hm]
  · exact ⟨D, mem.mpr (.inr ⟨hD,not_or.mp h⟩), hm⟩

structure RouteEnd (T T' : UnrootedBinaryTree X) (x d a b : X) : Prop where
  pair : EndPair T T' x a b
  route : OnRoute T' x a b d

theorem RouteEnd.other (h : RouteEnd T T' x d a b) : d ∉ ({b,a,x} : Finset X) := h.route.avoids

theorem RouteEnd.triple_size (h : RouteEnd T T' x d a b) : ({b,a,x} : Finset X).card = 3 := by
  simp [h.pair.ab.symm,h.pair.xa.symm,h.pair.xb.symm]

theorem SingleFront.routeEnd (h : SingleFront T T' x d a b) : RouteEnd T T' x d a b :=
  ⟨h.pair,h.route⟩

theorem RouteEnd.reduce (h : RouteEnd T T' x d a b) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U')
    (hmerge : ∀ F : Finpartition (Finset.univ : Finset X), IsAgreementForest T T' F →
      ∀ A ∈ F.parts, x ∈ A → A ⊆ {b,a,x} → ∀ z ∈ A, z = a ∨ z = b →
      ∀ P, IsForestFamilyOff T T' x P → P = F.parts.image (fun B => B.erase x) →
        {d} ∈ P → mafNumber U U' + 2 ≤ P.card) : mafNumber T T' = mafNumber U U' + 1 := by
  refine le_antisymm (mafNumber_le_succ_of_deletesTo hd hd') ?_
  obtain ⟨F, hf, hc⟩ := optimal T T'
  obtain ⟨A, hA, hx⟩ := F.exists_mem (Finset.mem_univ x)
  suffices mafNumber U U' + 2 ≤ F.parts.card by omega
  by_cases ht : A ⊆ {b,a,x}
  · by_cases hs : A ⊆ {x}
    · exact mafNumber_decrease_of_parts hd hd' hf (C := ∅)
        (pairsAgree_of_card_le_three (by simp)) (by simp)
        (by simpa using (show 1 ≤ (F.parts.filter (· ⊆ ({x} : Finset X))).card from
          Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hs⟩⟩))
    obtain ⟨z, hz, hzx⟩ := Finset.not_subset.mp hs
    have he : z = a ∨ z = b := by
      have := ht hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this hzx
      tauto
    have hxn : {x} ∉ F.parts := by
      intro hm
      exact Finset.disjoint_left.mp (F.disjoint hA hm (fun e => hzx (e ▸ hz))) hx (by simp)
    have hsg : {d} ∈ F.parts := by
      obtain ⟨B,hB,hb⟩ := F.exists_mem (Finset.mem_univ d)
      have hne : B ≠ A := fun he => h.other (ht (he ▸ hb))
      obtain ⟨S, hS, hi, ho⟩ := ((isAgreementForest_iff.mp hf).2 B hB A hA hne).2
      have hsub := h.route.small hS (hi hb) (Finset.mem_compl.mp (ho hx))
        (Finset.mem_compl.mp (ho hz)) he
      rwa [← Finset.Subset.antisymm (hi.trans hsub) (Finset.singleton_subset_iff.mpr hb)]
    have hdx : x ≠ d := fun e => h.other (by simp [e])
    exact (hmerge F hf A hA hx ht z hz he _ (erased_family hf hxn) rfl
      (Finset.mem_image.mpr ⟨{d},hsg,by simp [hdx]⟩)).trans Finset.card_image_le
  · have hh := Finset.card_le_univ ({d,b,a,x} : Finset X)
    rw [Finset.card_insert_of_notMem h.other, Finset.card_insert_of_notMem
      (by simp [h.pair.ab.symm,h.pair.xb.symm]), Finset.card_pair h.pair.xa.symm] at hh
    have := card_add_one_of_deletesTo hd.1
    exact h.pair.save hf hA hx ht hd hd' (by omega)

theorem FreeSide.keep (h : FreeSide T T' x M) (hp : IsForestFamilyOff T T' x P)
    (hd : d ∉ M) (hs : {d} ∈ P) :
    ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ {d} ∈ Q ∧ ∀ A ∈ Q, ¬ Across M A := by
  obtain ⟨a,b,c,hg,hx⟩ := h
  obtain ⟨Q,hq,hc,hn,hm⟩ := hg.block_parts hx hp.flip
  refine ⟨Q,hq.flip,hc,?_,fun A ha hh => hn A ha hh.compl⟩
  have hdx : d ≠ x := fun he => hp.notMem _ hs (by simp [he])
  obtain ⟨A,ha,hdA⟩ := hq.cover d hdx
  rcases hm A ha with rfl | ⟨B,hB,hab⟩
  · exact (hd (Heavy.inside hg hdA)).elim
  · have he := hp.eq_of_mem hB hs (hab hdA) (Finset.mem_singleton_self _)
    subst B
    exact Finset.Subset.antisymm hab (Finset.singleton_subset_iff.mpr hdA) ▸ ha

end WantedExt.Biology.TBRKernelWanted.Kernel
