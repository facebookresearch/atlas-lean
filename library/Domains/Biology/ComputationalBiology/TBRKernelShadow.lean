/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSingleFront

/-!
# Barriers with a protected side branch

An extra branch hanging off the end of a triple is harmless if all parts already respect
its boundary. This also applies when the extra branch is in the other tree.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x a b c d : X} {A B D K S M N L : Finset X} {P : Finset (Finset X)}

omit [Fintype X] in
theorem avoid_or_inside (h : ¬ Across M B) : Disjoint B M ∨ B ⊆ M := by
  by_cases hs : B ⊆ M
  · exact .inr hs
  · exact .inl (Finset.disjoint_left.mpr fun z hz hm => h ⟨⟨z, Finset.mem_inter.mpr ⟨hz, hm⟩⟩, hs⟩)

theorem shadow_sep (hm : ChainCond T M) (hc : ChainCond T (K ∪ M)) (hdis : Disjoint M K)
    (hn : ¬ Across M D) (hd : Disjoint D K) (hD : D.Nonempty) (hK : K.Nonempty) :
    Separates T K D := by
  rcases avoid_or_inside hn with hh | hh
  · exact hc.separate K D hK hD Finset.subset_union_left (fun _ he => Finset.mem_compl.mpr
      fun hm => (Finset.mem_union.mp hm).elim (Finset.disjoint_left.mp hd he)
        (Finset.disjoint_left.mp hh he))
  · exact (hm.separate D K hD hK hh (fun _ he => Finset.mem_compl.mpr
      (Finset.disjoint_right.mp hdis he))).symm

structure Shadow (T T' : UnrootedBinaryTree X) (S : Finset X) (a b c : X) (M N : Finset X) :
    Prop where
  gate : PairGate T T' S a b
  last : c ∉ insert b (insert a S)
  left : ChainCond T M
  right : ChainCond T' N
  triple : ChainCond T ({c, b, a} ∪ M)
  path : ChainCond T' (({c, b, a} ∪ S) ∪ N)
  disj : Disjoint M {c, b, a}
  disj' : Disjoint N {c, b, a}

theorem Shadow.obstruction (h : Shadow T T' S a b c M N) (hp : IsForestFamilyOff T T' x P)
    (hx : x ∈ S) (hm : ∀ D ∈ P, ¬ Across M D) (hb : B ∈ P) (hcr : Across S B)
    (haB : a ∈ B) (hbB : b ∈ B) (hsub : B ⊆ insert b (insert a S)) :
    c ∉ B ∧ {c} ∈ P ∧ Disjoint (B ∩ S) ({c, b, a} ∪ M) := by
  let K : Finset X := {c, b, a}
  have hcB : c ∉ B := fun he => h.last (hsub he)
  have haK : a ∈ K := by simp [K]
  have hcK : c ∈ K := by simp [K]
  have hcs : c ∉ S := fun he => h.last (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  have hbs : b ∉ S := fun he => h.gate.hb (Finset.mem_insert_of_mem he)
  have hsk : Disjoint S K := by simp [K, hcs, hbs, h.gate.ha]
  have hmB := (avoid_or_inside (hm B hb)).resolve_right
    (fun he => Finset.disjoint_right.mp h.disj haK (he haB))
  have hdk : Disjoint (B ∩ S) (K ∪ M) := Finset.disjoint_left.mpr fun _ he hg =>
    (Finset.mem_union.mp hg).elim (Finset.disjoint_left.mp hsk (Finset.mem_inter.mp he).2)
      (Finset.disjoint_left.mp hmB (Finset.mem_inter.mp he).1)
  obtain ⟨z, hz⟩ := hcr.1
  have hzout : z ∉ K ∪ M := Finset.disjoint_left.mp hdk hz
  have ha : a ∈ K ∪ M := Finset.mem_union_left _ haK
  obtain ⟨D, hd, hc⟩ := hp.cover c (fun e => hcs (e.symm ▸ hx))
  have hne : D ≠ B := fun e => hcB (e ▸ hc)
  have hsubD : D ⊆ K ∪ M := by
    by_contra he
    exact (hp.sep D hd B hb hne).1.not_across (h.triple.mem ha hzout)
      ⟨⟨c, Finset.mem_inter.mpr ⟨hc, Finset.mem_union_left _ hcK⟩⟩, he⟩
      ⟨⟨a, Finset.mem_inter.mpr ⟨haB, ha⟩⟩, fun hh => hzout (hh (Finset.mem_inter.mp hz).1)⟩
  have hmD := (avoid_or_inside (hm D hd)).resolve_right
    (fun he => Finset.disjoint_right.mp h.disj hcK (he hc))
  have heq : D = {c} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, ?_⟩
    intro y hy
    have hyK := (Finset.mem_union.mp (hsubD hy)).resolve_right (Finset.disjoint_left.mp hmD hy)
    have hyB : y ∉ B := fun hh => hne (hp.eq_of_mem hd hb hy hh)
    exact (Finset.mem_insert.mp hyK).resolve_right (fun hh => hyB
      ((Finset.insert_subset hbB (Finset.singleton_subset_iff.mpr haB)) hh))
  exact ⟨hcB, heq ▸ hd, hdk⟩

theorem Shadow.block (h : Shadow T T' S a b c M N) (hp : IsForestFamilyOff T T' x P)
    (hx : x ∈ S) (hm : ∀ D ∈ P, ¬ Across M D) (hn : ∀ D ∈ P, ¬ Across N D) :
    Uncross T T' x P S := by
  by_contra hno
  obtain ⟨B, hb, hcr, haB, hbB, hsub⟩ := h.gate.obstruction hp hx hno
  obtain ⟨hcB, hc, hdk⟩ := h.obstruction hp hx hm hb hcr haB hbB hsub
  let K : Finset X := {c, b, a}
  have hk : K.Nonempty := by simp [K]
  have hcs : c ∉ S := fun he => h.last (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  have hbs : b ∉ S := fun he => h.gate.hb (Finset.mem_insert_of_mem he)
  have hsk : Disjoint S K := by simp [K, hcs, hbs, h.gate.ha]
  have he : B ≠ {c} := fun e => hcB (e.symm ▸ Finset.mem_singleton_self _)
  have hsep : Separates T (B ∩ S) K ∧ Separates T' (B ∩ S) K := by
    have h₁ := h.triple.separate K (B ∩ S) hk hcr.1 Finset.subset_union_left
      (fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdk hz))
    exact ⟨h₁.symm, ⟨S, h.gate.edge, Finset.inter_subset_right,
      fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp hsk hz)⟩⟩
  have hother : ∀ D ∈ P, D ≠ B → ¬ Across S D := fun D hd hh hcr' =>
    (hp.sep D hd B hb hh).2.not_across h.gate.edge hcr' hcr
  apply hno
  refine uncross_replace hp (U := {B, {c}}) (V := {K, B ∩ S})
    (by simp [Finset.insert_subset_iff, hb, hc])
    (by rw [Finset.card_pair he]; exact Finset.card_le_two) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro D hd z hz
    rcases Finset.mem_insert.mp hd with hDB | hh
    · subst D
      by_cases hs : z ∈ S
      · exact ⟨B ∩ S, by simp, Finset.mem_inter.mpr ⟨hz, hs⟩⟩
      have he := hsub hz
      refine ⟨K, by simp, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, K] at he ⊢
      tauto
    · rw [Finset.mem_singleton.mp hh, Finset.mem_singleton] at hz
      exact ⟨K, by simp, by simp [K, hz]⟩
  · intro D hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Finset.disjoint_left.mp hsk hx
    · exact fun hx' => hp.notMem B hb (Finset.mem_inter.mp hx').1
  · intro D hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hk
    · exact hcr.1
  · intro D hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact pairsAgree_of_card_le_three Finset.card_le_three
    · exact (hp.agree B hb).mono Finset.inter_subset_left
  · intro D hd E he hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd he
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨hsep.1.symm, hsep.2.symm⟩
    · exact hsep
    · exact (hne rfl).elim
  · intro D hd E he hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd hne
    rcases hd with rfl | rfl
    · have hek : Disjoint E K := by
        have h₁ := separates_disjoint (hp.sep E he B hb hne.1).1
        have h₂ := separates_disjoint (hp.sep E he {c} hc hne.2).1
        simp [K, Finset.disjoint_right.mp h₁ haB, Finset.disjoint_right.mp h₁ hbB,
          Finset.disjoint_singleton_right.mp h₂]
      refine ⟨shadow_sep h.left h.triple h.disj (hm E he) hek (hp.ne E he) hk, ?_⟩
      rcases avoid_or_inside (hother E he hne.1) with hs | hs
      · rcases avoid_or_inside (hn E he) with hN | hN
        · have hh : E ⊆ ((K ∪ S) ∪ N)ᶜ := by
            intro z hz
            simp [Finset.disjoint_left.mp hek hz, Finset.disjoint_left.mp hs hz,
              Finset.disjoint_left.mp hN hz]
          exact h.path.separate K E hk (hp.ne E he)
            (Finset.subset_union_left.trans Finset.subset_union_left) hh
        · exact (h.right.separate E K (hp.ne E he) hk hN
            (fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp h.disj' hz))).symm
      · exact (show Separates T' E K from ⟨S, h.gate.edge, hs,
          fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp hsk hz)⟩).symm
    · obtain ⟨h₁, h₂⟩ := hp.sep B hb E he (Ne.symm hne.1)
      exact ⟨h₁.mono Finset.inter_subset_left le_rfl, h₂.mono Finset.inter_subset_left le_rfl⟩
  · intro D hd hne
    exact hother D hd (fun e => hne (by simp [e]))
  · intro D hd hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · obtain ⟨z, hz⟩ := hh.1
      exact Finset.disjoint_right.mp hsk (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    · exact hh.2 Finset.inter_subset_right

end WantedExt.Biology.TBRKernelWanted.Kernel
