/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRouteTest
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Reattaching a pair with reversed order

At one end of a path with two leaves, a third leaf is adjacent to the path. When both
trees exhibit the same end and no part crosses the path, we can attach the two leaves to
the part of this third leaf. Their order along the path does not matter.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x d w v a b : X} {A B D E K L R M N : Finset X} {P : Finset (Finset X)}

structure Corridor (T : UnrootedBinaryTree X) (x d w v : X) (L R : Finset X) : Prop where
  xd : x ≠ d
  xw : x ≠ w
  dw : d ≠ w
  tip : v ∈ L
  xdL : x ∉ L
  dL : d ∉ L
  wL : w ∉ L
  dR : d ∉ R
  wR : w ∉ R
  disj : Disjoint L R
  cover : ∀ z, z ≠ x → z ≠ d → z ≠ w → z ∈ L ∨ z ∈ R
  near : L ∈ edgeSplits T
  endSide : ChainCond T (L.erase v)
  far : ChainCond T R
  middle : SideOff T x (insert d L)

def attach (d w v : X) (A : Finset X) := if v ∈ A then insert d (insert w A) else A

theorem Corridor.extend (h : Corridor T x d w v L R) (ha : A ⊆ L) (hn : (L.erase v).Nonempty) :
    VirtualCherry T w v A (L.erase v)ᶜ ∧ VirtualCherry T d w (insert w A) Lᶜ := by
  have hw : w ∈ (L.erase v)ᶜ := Finset.mem_compl.mpr fun he => h.wL (Finset.mem_erase.mp he).2
  refine ⟨⟨compl_mem_edgeSplits (h.endSide hn ⟨w, hw⟩), hw, by simp, ?_⟩,
    ⟨compl_mem_edgeSplits h.near, Finset.mem_compl.mpr h.dL, Finset.mem_compl.mpr h.wL, ?_⟩⟩
  · intro z hz hm
    exact by_contra fun he => Finset.mem_compl.mp hm (Finset.mem_erase.mpr ⟨he, ha hz⟩)
  · intro z hz hm
    exact (Finset.mem_insert.mp hz).resolve_right fun he => Finset.mem_compl.mp hm (ha he)

theorem Corridor.agree (h : Corridor T x d w v L R) (h' : Corridor T' x w d v M N)
    (ha : A ⊆ L ∨ A ⊆ R) (ha' : A ⊆ M ∨ A ⊆ N) (hag : PairsAgree T T' A) :
    PairsAgree T T' (attach d w v A) := by
  unfold attach
  split_ifs with hv
  · have hh := ha.resolve_right (fun he => Finset.disjoint_left.mp h.disj h.tip (he hv))
    have hh' := ha'.resolve_right (fun he => Finset.disjoint_left.mp h'.disj h'.tip (he hv))
    by_cases hs : A ⊆ {v}
    · have he := Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr hv)
      rw [he]; exact pairsAgree_of_card_le_three Finset.card_le_three
    obtain ⟨u, hu, huv⟩ := Finset.not_subset.mp hs
    rw [Finset.mem_singleton] at huv
    have e₁ := h.extend hh ⟨u, Finset.mem_erase.mpr ⟨huv, hh hu⟩⟩
    have e₂ := h'.extend hh' ⟨u, Finset.mem_erase.mpr ⟨huv, hh' hu⟩⟩
    have he : VirtualCherry T' w v A (M.erase v)ᶜ := by
      exact ⟨e₂.1.side, by simp [h'.dL], e₂.1.right, e₂.1.only⟩
    have he' : VirtualCherry T' d w (insert w A) Mᶜ := by
      refine ⟨e₂.2.side, Finset.mem_compl.mpr h'.wL, Finset.mem_compl.mpr h'.dL, ?_⟩
      intro z hz hm
      exact (Finset.mem_insert.mp hz).resolve_right fun h₀ => Finset.mem_compl.mp hm (hh' h₀)
    exact e₁.2.agree he' (Finset.mem_insert_self _ _)
      (by simp [h.dw, show d ∉ A from fun hz => h.dL (hh hz)])
      (e₁.1.agree he hv (fun hz => h.wL (hh hz)) hag)
  · exact hag

theorem Corridor.separate (h : Corridor T x d w v L R) (ha : A ⊆ L ∨ A ⊆ R)
    (hb : B ⊆ L ∨ B ⊆ R) (hn : B.Nonempty) (hs : Separates T A B) (hv : v ∈ A) :
    Separates T (insert d (insert w A)) B := by
  have hA := ha.resolve_right (fun he => Finset.disjoint_left.mp h.disj h.tip (he hv))
  have hvb := Finset.disjoint_left.mp (separates_disjoint hs) hv
  rcases hb with hb | hb
  · have hsub : B ⊆ L.erase v := fun z hz => Finset.mem_erase.mpr ⟨fun he => hvb (he ▸ hz), hb hz⟩
    have hd : Disjoint (L.erase v)ᶜ B := Finset.disjoint_right.mpr fun _ hz he =>
      Finset.mem_compl.mp he (hsub hz)
    have hc : v ∈ (L.erase v)ᶜ := by simp
    have ht := compl_mem_edgeSplits (h.endSide (hn.mono hsub) ⟨v, hc⟩)
    have hdin : d ∈ (L.erase v)ᶜ := Finset.mem_compl.mpr fun he => h.dL (Finset.mem_erase.mp he).2
    have hwin : w ∈ (L.erase v)ᶜ := Finset.mem_compl.mpr fun he => h.wL (Finset.mem_erase.mp he).2
    exact (hs.enlarge ht hd hv hc hn).mono (Finset.insert_subset (Finset.mem_union_right _ hdin)
      (Finset.insert_subset (Finset.mem_union_right _ hwin) Finset.subset_union_left)) le_rfl
  · refine (show Separates T B (insert d (insert w A)) from ⟨R, h.far.mem (hn.mono hb).choose_spec
      h.dR, hb, ?_⟩).symm
    exact Finset.insert_subset (Finset.mem_compl.mpr h.dR) (Finset.insert_subset
      (Finset.mem_compl.mpr h.wR) (fun _ hz => Finset.mem_compl.mpr
        (Finset.disjoint_left.mp h.disj (hA hz))))

theorem Corridor.separate_attach (h : Corridor T x d w v L R) (ha : A ⊆ L ∨ A ⊆ R)
    (hb : B ⊆ L ∨ B ⊆ R) (hna : A.Nonempty) (hnb : B.Nonempty) (hs : Separates T A B) :
    Separates T (attach d w v A) (attach d w v B) := by
  unfold attach
  split_ifs with h₁ h₂ h₂
  · exact (Finset.disjoint_left.mp (separates_disjoint hs) h₁ h₂).elim
  · exact h.separate ha hb hnb hs h₁
  · exact (h.separate hb ha hna hs.symm h₂).symm
  · exact hs

end WantedExt.Biology.TBRKernelWanted.Kernel
