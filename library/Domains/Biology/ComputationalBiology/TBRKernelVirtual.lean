/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelShape
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Restoring a leaf next to a virtual cherry partner

An edge side meeting a part at exactly two taxa makes those taxa a cherry in the
restriction. An attachment on a neighbouring arm does not affect the extension if the
other parts stay on their respective sides of the attachment.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D E S L M N : Finset X} {x y a b c d : X} {P : Finset (Finset X)}

theorem Separates.enlarge (h : Separates T A B) (hc : C ∈ edgeSplits T)
    (hxb : Disjoint C B) (hy : y ∈ A) (hyc : y ∈ C) (hne : B.Nonempty) :
    Separates T (A ∪ C) B := by
  obtain ⟨D, hd, hi, ho⟩ := h
  rcases compatible_of_mem_edgeSplits hc hd with h | h | h | h
  · exact (Finset.disjoint_left.mp h hyc (hi hy)).elim
  · have hsub : C ⊆ D := fun z hz => by_contra fun hn =>
      Finset.disjoint_left.mp h hz (Finset.mem_compl.mpr hn)
    exact ⟨D, hd, Finset.union_subset hi hsub, ho⟩
  · have hsub : A ⊆ C := fun z hz => by_contra fun hn =>
      Finset.disjoint_right.mp h (hi hz) (Finset.mem_compl.mpr hn)
    exact ⟨C, hc, Finset.union_subset hsub le_rfl,
      fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp hxb hz)⟩
  · obtain ⟨b, hb⟩ := hne
    exact (Finset.disjoint_right.mp h (ho hb)
      (Finset.mem_compl.mpr (Finset.disjoint_right.mp hxb hb))).elim

structure VirtualCherry (T : UnrootedBinaryTree X) (x y : X) (A : Finset X) (C : Finset X) :
    Prop where
  side : C ∈ edgeSplits T
  left : x ∈ C
  right : y ∈ C
  only : ∀ z ∈ A, z ∈ C → z = y

theorem VirtualCherry.outside (h : VirtualCherry T x y A C) (hs : D ⊆ A) (hy : y ∉ D) :
    Disjoint C D := Finset.disjoint_right.mpr fun z hz he => hy (h.only z (hs hz) he ▸ hz)

theorem VirtualCherry.transfer (h : VirtualCherry T x y A C)
    (hd : D ⊆ A) (hD : D.Nonempty) (hy : y ∉ D) :
    Separates T {x, a} D ↔ Separates T {y, a} D := by
  have dis := h.outside hd hy
  constructor
  · intro hs
    exact (hs.enlarge h.side dis (y := x) (by simp) h.left hD).mono
      (by simp [Finset.insert_subset_iff, h.right]) le_rfl
  · intro hs
    exact (hs.enlarge h.side dis (y := y) (by simp) h.right hD).mono
      (by simp [Finset.insert_subset_iff, h.left]) le_rfl

theorem VirtualCherry.agree (h : VirtualCherry T x y A C) (h' : VirtualCherry T' x y A E)
    (hy : y ∈ A) (hx : x ∉ A) (hag : PairsAgree T T' A) : PairsAgree T T' (insert x A) := by
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have main : ∀ U ⊆ insert x A, ∀ V ⊆ insert x A, U.card = 2 → V.card = 2 → Disjoint U V →
      x ∈ U → (Separates T U V ↔ Separates T' U V) := by
    intro U hu V hv hU hV hdis hxu
    obtain ⟨a, hax, rfl⟩ := exists_eq_pair_of_mem hU hxu
    have ha : a ∈ A := (Finset.mem_insert.mp (hu (by simp))).resolve_left hax
    have hxV := Finset.disjoint_left.mp hdis hxu
    have haV : a ∉ V := Finset.disjoint_left.mp hdis (by simp)
    have hv' : V ⊆ A := fun z hz => (Finset.mem_insert.mp (hv hz)).resolve_left
      (fun e => hxV (e ▸ hz))
    by_cases hay : a = y
    · subst a
      have sep : ∀ {W : UnrootedBinaryTree X} {M}, VirtualCherry W x y A M →
          Separates W {x, y} V := fun hh => ⟨_, hh.side,
        by simp [Finset.insert_subset_iff, hh.left, hh.right], fun z hz =>
          Finset.mem_compl.mpr (Finset.disjoint_right.mp (hh.outside hv' haV) hz)⟩
      exact iff_of_true (sep h) (sep h')
    by_cases hyV : y ∈ V
    · obtain ⟨b, hby, rfl⟩ := exists_eq_pair_of_mem hV hyV
      have hb : b ∈ A := hv' (by simp)
      have hsub : ({a, b} : Finset X) ⊆ A := by simp [Finset.insert_subset_iff, ha, hb]
      have hny : y ∉ ({a, b} : Finset X) := by simp [(Ne.symm hay), hby.symm]
      have no : ∀ {W : UnrootedBinaryTree X} {M}, VirtualCherry W x y A M →
          ¬ Separates W {x, a} {y, b} := fun hh => not_separates_of_separates
        ⟨_, hh.side, by simp [Finset.insert_subset_iff, hh.left, hh.right], fun z hz =>
          Finset.mem_compl.mpr (Finset.disjoint_right.mp (hh.outside hsub hny) hz)⟩
      exact iff_of_false (no h) (no h')
    have hn : V.Nonempty := Finset.card_pos.mp (by omega)
    rw [h.transfer (a := a) hv' hn hyV, h'.transfer (a := a) hv' hn hyV]
    exact hag _ (by simp [Finset.insert_subset_iff, hy, ha]) _ hv'
      (Finset.card_pair (Ne.symm hay)) hV (by simp [Finset.disjoint_insert_left, hyV, haV])
  intro U hu V hv hU hV hdis
  by_cases hxU : x ∈ U
  · exact main U hu V hv hU hV hdis hxU
  by_cases hxV : x ∈ V
  · have hh := main V hv U hu hV hU hdis.symm hxV
    exact ⟨fun h => (hh.mp h.symm).symm, fun h => (hh.mpr h.symm).symm⟩
  exact hag U (fun _ he => (Finset.mem_insert.mp (hu he)).resolve_left (fun e => hxU (e ▸ he))) V
    (fun _ he => (Finset.mem_insert.mp (hv he)).resolve_left (fun e => hxV (e ▸ he))) hU hV hdis

/- A protected set is a whole side avoided by the two partners. -/
structure Covering (T : UnrootedBinaryTree X) (x y : X) (M N : Finset X) : Prop where
  m : ChainCond T M
  n : ChainCond T N
  xm : x ∉ M
  xn : x ∉ N
  ym : y ∉ M
  yn : y ∉ N
  edge : insert x (insert y (M ∪ N)) ∈ edgeSplits T

theorem Covering.certify (h : Covering T x y M N) (hp : IsForestFamilyOff T T' x P)
    (hn : ∀ B ∈ P, ¬ Across M B ∧ ¬ Across N B) (ha : A ∈ P) (hy : y ∈ A) :
    VirtualCherry T x y A (insert x (insert y (M ∪ N))) ∧
    ∀ B ∈ P, B ≠ A → Separates T (insert x A) B := by
  have hdis : Disjoint A (M ∪ N) := by
    refine Finset.disjoint_left.mpr fun z hz hm => ?_
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (hn A ha).1 ⟨⟨z, Finset.mem_inter.mpr ⟨hz, hm⟩⟩, fun he => h.ym (he hy)⟩
    · exact (hn A ha).2 ⟨⟨z, Finset.mem_inter.mpr ⟨hz, hm⟩⟩, fun he => h.yn (he hy)⟩
  refine ⟨⟨h.edge, by simp, by simp, ?_⟩, ?_⟩
  · intro z hz hm
    have hzx : z ≠ x := fun e => hp.notMem _ ha (e ▸ hz)
    exact (Finset.mem_insert.mp ((Finset.mem_insert.mp hm).resolve_left hzx)).resolve_right
      (Finset.disjoint_left.mp hdis hz)
  · intro B hb hne
    have aux : ∀ D : Finset X, ChainCond T D → D ⊆ M ∪ N → x ∉ D → ¬ Across D B →
        ¬ Disjoint B D → Separates T (insert x A) B := by
      intro D hd hs hx hn' hd'
      obtain ⟨z, hz, hm⟩ := Finset.not_disjoint_iff.mp hd'
      have hsub : B ⊆ D := by_contra fun hh => hn' ⟨⟨z, Finset.mem_inter.mpr ⟨hz, hm⟩⟩, hh⟩
      exact (show Separates T B (insert x A) from ⟨D, hd.mem hm hx, hsub,
        Finset.insert_subset (Finset.mem_compl.mpr hx) (fun _ hh => Finset.mem_compl.mpr fun he =>
          Finset.disjoint_left.mp hdis hh (hs he))⟩).symm
    by_cases h₁ : Disjoint B M
    · by_cases h₂ : Disjoint B N
      · have hby : y ∉ B := fun hh => hne (hp.eq_of_mem hb ha hh hy)
        have hd : Disjoint (insert x (insert y (M ∪ N))) B := by
          simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
          exact ⟨hp.notMem B hb, hby, h₁.symm, h₂.symm⟩
        exact ((hp.sep A ha B hb hne.symm).1.enlarge h.edge hd hy (by simp) (hp.ne _ hb)).mono
          (Finset.insert_subset (by simp) Finset.subset_union_left) le_rfl
      · exact aux N h.n Finset.subset_union_right h.xn (hn B hb).2 h₂
    · exact aux M h.m Finset.subset_union_left h.xm (hn B hb).1 h₁

theorem IsForestFamilyOff.flip (hp : IsForestFamilyOff T T' x P) :
    IsForestFamilyOff T' T x P :=
  ⟨hp.disj, hp.cover, hp.notMem, hp.ne, fun _ ha => (hp.agree _ ha).symm,
    fun _ ha _ hb he => (hp.sep _ ha _ hb he).symm⟩

theorem restore_virtual {M' N' : Finset X} (h : Covering T x y M N) (h' : Covering T' x y M' N')
    (hxy : x ≠ y) (hp : IsForestFamilyOff T T' x P)
    (hn : ∀ B ∈ P, ¬ Across M B ∧ ¬ Across N B) (hn' : ∀ B ∈ P, ¬ Across M' B ∧ ¬ Across N' B) :
    mafNumber T T' + 1 ≤ P.card := by
  obtain ⟨A, ha, hy⟩ := hp.cover y hxy.symm
  obtain ⟨h₁, h₂⟩ := h.certify hp hn ha hy
  obtain ⟨h₃, h₄⟩ := h'.certify hp.flip hn' ha hy
  have hh := h₁.agree h₃ hy (hp.notMem _ ha) (hp.agree A ha)
  have hm : ∀ D ∈ P, ¬ Disjoint D (insert x A) → D ⊆ insert x A := by
    intro D hd hnd
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hnd
    have hzA := (Finset.mem_insert.mp hz').resolve_left fun he => hp.notMem D hd (he ▸ hz)
    rw [hp.eq_of_mem hd ha hz hzA]
    exact Finset.subset_insert _ _
  obtain ⟨Q, hq, hqp⟩ := hp.replace (Finset.mem_insert_self _ _) hh hm
    ⟨A, ha, Finset.subset_insert _ _⟩ (by
      intro B hb hdis
      have hne : B ≠ A := fun e => Finset.disjoint_left.mp hdis (e.symm ▸ hy)
        (Finset.mem_insert_of_mem hy)
      exact ⟨h₂ B hb hne, h₄ B hb hne⟩)
  exact hq.mafNumber_succ_le.trans hqp

end WantedExt.Biology.TBRKernelWanted.Kernel
