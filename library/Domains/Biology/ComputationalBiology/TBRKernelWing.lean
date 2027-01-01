/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelInterior

/-!
# Two exposed leaves of a split

If a cherry is reached through a side with two exposed leaves, both leaves are on
the route to the cherry unless one belongs to it. A lower bound on the length of
either side suffices to exclude that coincidence.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E F G H S L R K : Finset X} {x y z a b u v : X} {n : ℕ}

structure Wing (T : UnrootedBinaryTree X) (D : Finset X) (y z : X) (L : Finset X) : Prop where
  side : D ∈ edgeSplits T
  first : y ∉ insert z L
  second : z ∉ L
  middle : ChainCond T (insert z L)
  far : ChainCond T L
  eq : D = insert y (insert z L)

theorem Run.wings (h : Run T T' D F (n + 2)) (hd : D ∈ edgeSplits T) (hf : F ∈ edgeSplits T') :
    ∃ y z L R, Wing T D y z L ∧ Wing T' F y z R := by
  cases h with | step y h hy hy' _ _ =>
  cases h with | step z h hz hz' hm hm' =>
  exact ⟨y,z,_,_,⟨hd,hy,hz,hm,h.conds.1,rfl⟩,⟨hf,hy',hz',hm',h.conds.2,rfl⟩⟩

theorem Wing.ne (h : Wing T D y z L) : y ≠ z := fun e => h.first (by simp [e])

theorem Wing.left (h : Wing T D y z L) : y ∈ D := by rw [h.eq]; simp

theorem Wing.right (h : Wing T D y z L) : z ∈ D := by rw [h.eq]; simp

theorem Wing.size (h : Wing T D y z L) : D.card = L.card + 2 := by
  rw [h.eq, Finset.card_insert_of_notMem h.first, Finset.card_insert_of_notMem h.second]

theorem Wing.sub (h : Wing T D y z L) : L ⊆ D := by
  rw [h.eq]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

theorem Wing.avoid (h : Wing T D y z L) (hk : K ∈ edgeSplits T) (hc : 1 < K.card)
    (hx : x ∉ D) (hx' : x ∉ K) (hlt : K.card + 1 < D.card) : y ∉ K ∧ z ∉ K := by
  have he : ChainCond T (D.erase y) := by rw [h.eq,Finset.erase_insert h.first]; exact h.middle
  have h₁ := tip_avoids_large h.side h.left he hk hc (by omega) hx hx'
  have h₂ := h.middle.mem (Finset.mem_insert_self _ _) h.first
  have hx₁ : x ∉ insert z L := fun hm => hx (by rw [h.eq]; exact Finset.mem_insert_of_mem hm)
  have ht : ChainCond T ((insert z L).erase z) := by rw [Finset.erase_insert h.second]; exact h.far
  exact ⟨h₁,tip_avoids_large h₂ (Finset.mem_insert_self _ _) ht hk hc
    (by rw [Finset.card_insert_of_notMem h.second]; have := h.size; omega) hx₁ hx'⟩

theorem Wing.contains (h : Wing T D y z L) (hp : EndPair T' T x a b) (hx : x ∉ D)
    (ha : a ∈ D) : b ∈ D := by
  have hxs : x ∉ ({a,b} : Finset X) := by simp [hp.xa,hp.xb]
  by_cases hs : D ⊆ {a,b}
  · have he := Finset.eq_of_subset_of_card_le hs (by
      rw [Finset.card_pair hp.ab]
      have := h.size
      omega)
    rw [he]; simp
  obtain ⟨w,hw,hw'⟩ := Finset.not_subset.mp hs
  exact split_include (T := T) (fun _ _ => h.side) (fun _ _ => hp.pair) ha (by simp) hw hw'
    hx hxs (by simp)

theorem Wing.cherry_away (h : Wing T D y z L) (h' : Wing T' F y z R)
    (hp : EndPair T' T x a b) (hx : x ∉ D) (ha : a ∈ D) (hu : u ∉ D) (hu' : u ∉ F) (hux : u ≠ x)
    (hn : 3 < D.card ∨ 4 < F.card ∨ D.card = 2 ∧ 3 < F.card) : a ∈ L ∧ b ∈ L := by
  have hb := h.contains hp hx ha
  have huK : u ∉ ({b,a,x} : Finset X) := by
    simp [hux,show u ≠ a from fun e => hu (e.symm ▸ ha),show u ≠ b from fun e => hu (e.symm ▸ hb)]
  have hc : ({b,a,x} : Finset X).card = 3 := by simp [hp.ab.symm,hp.xa.symm,hp.xb.symm]
  have he : y ∉ ({a,b} : Finset X) ∧ z ∉ ({a,b} : Finset X) := by
    rcases hn with hn | hn | ⟨hn,hn'⟩
    · exact h.avoid hp.pair (by rw [Finset.card_pair hp.ab]; decide) hx
        (by simp [hp.xa,hp.xb]) (by rw [Finset.card_pair hp.ab]; omega)
    · have hh := h'.avoid hp.triple (by omega) hu' huK (by omega)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh ⊢
      tauto
    · have ht : ChainCond T' (F.erase y) := by
        rw [h'.eq,Finset.erase_insert h'.first]; exact h'.middle
      have hy := tip_avoids_large h'.side h'.left ht hp.triple (by omega) (by omega) hu' huK
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
        (by rw [hn, Finset.card_pair hp.ab])
      have hh := h.left
      rw [← heq] at hh
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh hy
      tauto
  have hs := h.eq
  rw [hs] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he ha hb
  exact ⟨(ha.resolve_left (Ne.symm he.1.1)).resolve_left (Ne.symm he.2.1),
    (hb.resolve_left (Ne.symm he.1.2)).resolve_left (Ne.symm he.2.2)⟩

theorem Wing.route (h : Wing T D y z L) (hx : x ∉ D) (ha : a ∈ L) (hb : b ∈ L) :
    OnRoute T x a b y ∧ OnRoute T x a b z := by
  have hs : ChainCond T (insert y (insert z L)) := by rw [← h.eq]; exact fun _ _ => h.side
  rw [h.eq] at hx
  exact ⟨OnRoute.of_tail h.middle hs h.first hx (Finset.mem_insert_of_mem ha)
    (Finset.mem_insert_of_mem hb), OnRoute.of_tail h.far h.middle h.second
      (fun he => hx (Finset.mem_insert_of_mem he)) ha hb⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
