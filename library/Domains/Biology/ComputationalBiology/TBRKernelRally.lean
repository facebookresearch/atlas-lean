/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelMixed

/-!
# Regrouping leaves at a singleton break

Two singleton leaves on a route allow us to replace an agreeing set by one part.
It must be pendant in one tree, and lie between two splits in the other. If a third
part cannot be found inside the set, the two exterior sides must already be separated.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x d a b v w z : X} {P : Finset (Finset X)} {A K L R S : Finset X}
  {F : Finpartition (Finset.univ : Finset X)}

structure Rally (T T' : UnrootedBinaryTree X) (x d a b v : X) (K L R : Finset X) : Prop where
  front : RouteEnd T T' x d a b
  ne : d ≠ v
  route : OnRoute T' x a b v
  inside : d ∈ K ∧ v ∈ K
  outside : x ∉ K
  agree : PairsAgree T T' K
  lk : Disjoint L K
  rk : Disjoint R K
  lr : Disjoint L R
  cover : ∀ z, z ≠ x → z ∉ K → z ∈ L ∨ z ∈ R
  ends : (ChainCond T' L ∧ ChainCond T' R ∧ K ∈ edgeSplits T ∧
      ∃ S ∈ edgeSplits T', x ∈ S ∧ a ∉ S ∧ b ∉ S ∧ L ⊆ S ∧ R ⊆ Sᶜ) ∨
    (ChainCond T L ∧ ChainCond T R ∧ insert x K ∈ edgeSplits T' ∧
      a ∉ insert x K ∧ b ∉ insert x K ∧ ∃ w ∈ K, w ≠ d ∧ w ≠ v)

theorem OnRoute.singleton (h : OnRoute T' x a b v) (hf : IsAgreementForest T T' F)
    (hA : A ∈ F.parts) (hx : x ∈ A) (ht : A ⊆ {b,a,x}) (hz : z ∈ A) (he : z = a ∨ z = b) :
    {v} ∈ F.parts.image (fun B => B.erase x) := by
  obtain ⟨B,hB,hv⟩ := F.exists_mem (Finset.mem_univ v)
  have hne : B ≠ A := fun e => h.avoids (ht (e ▸ hv))
  obtain ⟨D,hD,hi,ho⟩ := ((isAgreementForest_iff.mp hf).2 B hB A hA hne).2
  have hsub := h.small hD (hi hv) (Finset.mem_compl.mp (ho hx)) (Finset.mem_compl.mp (ho hz)) he
  have hEq := Finset.Subset.antisymm (hi.trans hsub) (Finset.singleton_subset_iff.mpr hv)
  have hn : x ∉ B := fun hm => Finset.mem_compl.mp (ho hx) (hi hm)
  exact Finset.mem_image.mpr ⟨B,hB,(Finset.erase_eq_of_notMem hn).trans hEq⟩

theorem Rally.third (h : Rally T T' x d a b v K L R) (hp : IsForestFamilyOff T T' x P)
    (hd : {d} ∈ P) (hv : {v} ∈ P) (hw : w ∈ K) (hwd : w ≠ d) (hwv : w ≠ v)
    (hn : ∀ B ∈ P, ¬ Across (insert x K) B) : 3 ≤ (P.filter (· ⊆ K)).card := by
  obtain ⟨B,hB,hm⟩ := hp.cover w (fun e => h.outside (e ▸ hw))
  have h₁ : B ≠ {d} := fun e => hwd (Finset.mem_singleton.mp (e ▸ hm))
  have h₂ : B ≠ {v} := fun e => hwv (Finset.mem_singleton.mp (e ▸ hm))
  have h₃ : ({d} : Finset X) ≠ {v} := by simpa using h.ne
  have hsub := (avoid_or_inside (hn B hB)).resolve_left
    (fun hh => Finset.disjoint_left.mp hh hm (Finset.mem_insert_of_mem hw))
  have hb : B ⊆ K := fun _ hz => (Finset.mem_insert.mp (hsub hz)).resolve_left
    (fun e => hp.notMem _ hB (e ▸ hz))
  have hs : ({B,{d},{v}} : Finset (Finset X)) ⊆ P.filter (· ⊆ K) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
    exact ⟨⟨hB,hb⟩,⟨hd,h.inside.1⟩,hv,h.inside.2⟩
  have := Finset.card_le_card hs
  rwa [Finset.card_insert_of_notMem (by simp [h₁,h₂]),Finset.card_pair h₃] at this

theorem Rally.maf_eq (h : Rally T T' x d a b v K L R) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' + 1 := by
  apply h.front.reduce hd hd'
  intro F hf A hA hx ht z hz he P hp heq hs
  have hv : {v} ∈ P := by rw [heq]; exact h.route.singleton hf hA hx ht hz he
  have hn : ∀ S ∈ edgeSplits T', x ∈ S → a ∉ S → b ∉ S → ∀ B ∈ P, ¬ Across S B :=
    fun _ hS hx' ha hb _ hB => erased_avoids hf hA hx ht hz he hS hx' ha hb (heq ▸ hB)
  have hK : K.Nonempty := ⟨_,h.inside.1⟩
  let Q := insert K (trims P L ∪ trims P R)
  suffices IsForestFamilyOff T T' x Q ∧ Q.card + 1 ≤ P.card by
    obtain ⟨hq,hc⟩ := this
    have := mafNumber_le_cover_off hd hd' hq.disj hq.cover hq.agree hq.sep
    omega
  rcases h.ends with ⟨hl,hr,hk,S,hS,hx',ha,hb,hls,hrs⟩ | ⟨hl,hr,hk,ha,hb,w,hw,hwd,hwv⟩
  · refine ⟨(cut_family_of_sep hp hl hr hK h.agree h.lk h.rk h.lr.symm h.cover h.outside
      ?_).1,cut_saving_bound hp.flip hl h.lk h.rk h.lr (.inr ⟨?_,?_⟩)⟩
    · intro B _ D _ _ hdis
      exact (show Separates T K D from ⟨K,hk,le_rfl,fun _ hm =>
        Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hm)⟩).symm
    · exact Finset.one_lt_card_iff.mpr ⟨{d},{v},Finset.mem_filter.mpr
        ⟨hs,Finset.singleton_subset_iff.mpr h.inside.1⟩,
        Finset.mem_filter.mpr ⟨hv,Finset.singleton_subset_iff.mpr h.inside.2⟩,by simpa using h.ne⟩
    · refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hB
      obtain ⟨hm,y,hy⟩ := Finset.mem_filter.mp h₁
      obtain ⟨u,hu⟩ := (Finset.mem_filter.mp h₂).2
      rw [Finset.mem_inter] at hy hu
      exact hn S hS hx' ha hb B hm ⟨⟨y,Finset.mem_inter.mpr ⟨hy.1,hls hy.2⟩⟩,
        fun hsub => Finset.mem_compl.mp (hrs hu.2) (hsub hu.1)⟩
  · have hc := h.third hp hs hv hw hwd hwv (hn _ hk (by simp) ha hb)
    refine ⟨(cut_family_of_sep hp.flip hl hr hK h.agree.symm h.lk h.rk h.lr.symm h.cover h.outside
      ?_).1.flip,cut_saving_bound hp hl h.lk h.rk h.lr (.inl hc)⟩
    intro B hB D _ hi hdis
    refine (show Separates T' K D from ⟨_,hk,Finset.subset_insert _ _,fun _ hm =>
      Finset.mem_compl.mpr ?_⟩).symm
    exact fun h' => (Finset.mem_insert.mp h').elim (fun e => hp.notMem _ hB (e ▸ hi hm))
      (Finset.disjoint_left.mp hdis hm)

end WantedExt.Biology.TBRKernelWanted.Kernel
