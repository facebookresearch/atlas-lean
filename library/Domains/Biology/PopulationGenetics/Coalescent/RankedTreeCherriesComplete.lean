/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Disanto and Wiehe's cherry generating function — complete proofs

Source: Filippo Disanto and Thomas Wiehe, *Exact enumeration of cherries and pitchforks in
ranked trees under the coalescent model*, Mathematical Biosciences 242 (2013), 195–200,
[arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3), equation (2), Proposition 1,
Proposition 2, and §3.1.2.
-/

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
open Finset

namespace WantedExt.Biology.RankedTreeCherriesWanted

open scoped Pointwise

section Helpers

/-! ### Part 1: Block invariants and disjointness of cherries -/

private lemma isCoalescence_nonempty {α : Type*} [DecidableEq α] {S S' : Finset (Finset α)}
    (h : IsCoalescence S S') (hS : ∀ B ∈ S, B.Nonempty) : ∀ B ∈ S', B.Nonempty := by
  obtain ⟨X, hX, Y, hY, -, rfl⟩ := h
  intro B hB
  simp only [mem_insert, mem_erase] at hB
  rcases hB with rfl | ⟨-, -, hB⟩
  · exact (hS X hX).mono subset_union_left
  · exact hS B hB

private lemma isCoalescence_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {S S' : Finset (Finset α)} (h : IsCoalescence S S')
    (hS : (S : Set (Finset α)).PairwiseDisjoint id) :
    (S' : Set (Finset α)).PairwiseDisjoint id := by
  obtain ⟨X, hX, Y, hY, -, rfl⟩ := h
  intro A hA B hB hAB
  simp only [mem_coe, mem_insert, mem_erase] at hA hB
  rcases hA with rfl | ⟨hAY, hAX, hAS⟩
  · rcases hB with rfl | ⟨hBY, hBX, hBS⟩
    · exact absurd rfl hAB
    · change Disjoint (X ∪ Y) B
      exact Finset.disjoint_union_left.2
        ⟨show Disjoint X B from hS (mem_coe.2 hX) (mem_coe.2 hBS) (Ne.symm hBX),
         show Disjoint Y B from hS (mem_coe.2 hY) (mem_coe.2 hBS) (Ne.symm hBY)⟩
  · rcases hB with rfl | ⟨hBY, hBX, hBS⟩
    · change Disjoint A (X ∪ Y)
      exact Finset.disjoint_union_right.2
        ⟨show Disjoint A X from hS (mem_coe.2 hAS) (mem_coe.2 hX) hAX,
         show Disjoint A Y from hS (mem_coe.2 hAS) (mem_coe.2 hY) hAY⟩
    · exact hS (mem_coe.2 hAS) (mem_coe.2 hBS) hAB

private lemma isCoalescence_subset_next {α : Type*} [DecidableEq α] {S S' : Finset (Finset α)}
    (h : IsCoalescence S S') {B : Finset α} (hB : B ∈ S) :
    ∃ C ∈ S', B ⊆ C := by
  obtain ⟨X, -, Y, -, -, rfl⟩ := h
  by_cases hBX : B = X
  · rw [hBX]; exact ⟨X ∪ Y, mem_insert_self _ _, subset_union_left⟩
  · by_cases hBY : B = Y
    · rw [hBY]; exact ⟨X ∪ Y, mem_insert_self _ _, subset_union_right⟩
    · exact ⟨B, mem_insert_of_mem (mem_erase.2 ⟨hBY, mem_erase.2 ⟨hBX, hB⟩⟩), Subset.rfl⟩

private lemma isCoalescence_union_not_mem {α : Type*} [DecidableEq α]
    {S : Finset (Finset α)} (hne : ∀ B ∈ S, B.Nonempty)
    (hd : (S : Set (Finset α)).PairwiseDisjoint id)
    {X Y : Finset α} (hX : X ∈ S) (hY : Y ∈ S) (hXY : X ≠ Y) :
    X ∪ Y ∉ S := by
  intro hmem
  have hdisj := hd hX hY hXY
  have h1 : X ∪ Y ≠ X := by
    intro heq
    obtain ⟨y, hy⟩ := hne Y hY
    have : y ∈ X := heq ▸ mem_union_right X hy
    exact disjoint_left.1 hdisj this hy
  have h2 := hd hmem hX h1
  obtain ⟨x, hx⟩ := hne X hX
  exact disjoint_left.1 h2 (mem_union_left Y hx) hx

private lemma isCoalescence_card {α : Type*} [DecidableEq α] {S S' : Finset (Finset α)}
    (hne : ∀ B ∈ S, B.Nonempty) (hd : (S : Set (Finset α)).PairwiseDisjoint id)
    (h : IsCoalescence S S') : S'.card + 1 = S.card := by
  obtain ⟨X, hX, Y, hY, hXY, rfl⟩ := h
  have hnot : X ∪ Y ∉ (S.erase X).erase Y := fun hm =>
    isCoalescence_union_not_mem hne hd hX hY hXY (mem_of_mem_erase (mem_of_mem_erase hm))
  rw [card_insert_of_notMem hnot, card_erase_of_mem (mem_erase.2 ⟨hXY.symm, hY⟩),
    card_erase_of_mem hX]
  have h2 : 2 ≤ S.card := by
    have hsub : ({X, Y} : Finset (Finset α)) ⊆ S := by
      intro B hB
      simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl <;> assumption
    calc 2 = ({X, Y} : Finset (Finset α)).card := (card_pair hXY).symm
      _ ≤ S.card := card_le_card hsub
  omega

private lemma isCoalescence_sdiff {α : Type*} [DecidableEq α] {S : Finset (Finset α)}
    (hne : ∀ B ∈ S, B.Nonempty) (hd : (S : Set (Finset α)).PairwiseDisjoint id)
    {X Y : Finset α} (hX : X ∈ S) (hY : Y ∈ S) (hXY : X ≠ Y) :
    let S' := insert (X ∪ Y) ((S.erase X).erase Y)
    S \ S' = {X, Y} ∧ S' \ S = {X ∪ Y} := by
  intro S'
  have hnot : X ∪ Y ∉ S := isCoalescence_union_not_mem hne hd hX hY hXY
  have hneX : X ≠ X ∪ Y := fun h => hnot (h ▸ hX)
  have hneY : Y ≠ X ∪ Y := fun h => hnot (h ▸ hY)
  constructor
  · ext B
    simp only [S', mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hBS, hnot'⟩
      by_contra h
      push Not at h
      exact hnot' (Or.inr ⟨h.2, h.1, hBS⟩)
    · rintro (rfl | rfl)
      · exact ⟨hX, by rintro (h | ⟨-, h, -⟩) <;> first | exact hneX h | exact h rfl⟩
      · exact ⟨hY, by rintro (h | ⟨h, -, -⟩) <;> first | exact hneY h | exact h rfl⟩
  · ext B
    simp only [S', mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨-, -, hBS⟩, hnotS⟩
      · rfl
      · exact absurd hBS hnotS
    · rintro rfl
      exact ⟨Or.inl rfl, hnot⟩

private lemma partitionsOf_invar {n : ℕ} (h : RankedHistory n) :
    ∀ t < n,
      (∀ B ∈ (partitionsOf h).getD t ∅, B.Nonempty) ∧
      (((partitionsOf h).getD t ∅ : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro t ht
  induction t with
  | zero =>
    rw [partitionsOf_getD_zero]
    constructor
    · intro B hB
      obtain ⟨a, -, rfl⟩ := mem_image.1 hB
      exact singleton_nonempty a
    · intro A hA B hB hAB
      simp only [mem_coe, mem_image, mem_univ, true_and] at hA hB
      obtain ⟨a, rfl⟩ := hA
      obtain ⟨b, rfl⟩ := hB
      exact disjoint_singleton.2 fun hab => hAB (congrArg _ hab)
  | succ t ih =>
    obtain ⟨hne, hd⟩ := ih (by omega)
    have hstep : IsCoalescence ((partitionsOf h).getD t ∅) ((partitionsOf h).getD (t + 1) ∅) :=
      partitionsOf_getD_succ h ht
    exact ⟨isCoalescence_nonempty hstep hne, isCoalescence_pairwiseDisjoint hstep hd⟩

private lemma partitionsOf_subset_later {n : ℕ} (h : RankedHistory n) {s t : ℕ}
    (hst : s ≤ t) (ht : t < n) {B : Finset (Fin n)} (hB : B ∈ (partitionsOf h).getD s ∅) :
    ∃ C ∈ (partitionsOf h).getD t ∅, B ⊆ C := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact ⟨B, hB, Subset.rfl⟩
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact ⟨B, hB, Subset.rfl⟩
    · obtain ⟨C, hC, hBC⟩ := ih (by omega) (by omega)
      have hstep : IsCoalescence ((partitionsOf h).getD t ∅) ((partitionsOf h).getD (t + 1) ∅) :=
        partitionsOf_getD_succ h ht
      obtain ⟨D, hD, hCD⟩ := isCoalescence_subset_next hstep hC
      exact ⟨D, hD, hBC.trans hCD⟩

private lemma mem_blocksOfCard_iff {k n : ℕ} (h : RankedHistory n) {B : Finset (Fin n)} :
    B ∈ blocksOfCard k (partitionsOf h) ↔
      (∃ t < n, B ∈ (partitionsOf h).getD t ∅) ∧ B.card = k := by
  simp only [blocksOfCard, mem_filter, mem_biUnion, List.mem_toFinset, id_eq]
  constructor
  · rintro ⟨⟨S, hS, hBS⟩, hc⟩
    rw [List.mem_iff_getElem] at hS
    obtain ⟨t, ht, rfl⟩ := hS
    have ht' : t < n := by rwa [length_partitionsOf] at ht
    refine ⟨⟨t, ht', ?_⟩, hc⟩
    rwa [List.getD_eq_getElem _ ∅ ht]
  · rintro ⟨⟨t, ht, hBt⟩, hc⟩
    have ht' : t < (partitionsOf h).length := by rwa [length_partitionsOf]
    refine ⟨⟨(partitionsOf h).getD t ∅, ?_, hBt⟩, hc⟩
    rw [List.getD_eq_getElem _ ∅ ht']
    exact List.getElem_mem ht'

/-- Any two blocks occurring in `partitionsOf h` are either disjoint or nested. -/
private lemma partitionsOf_laminar {n : ℕ} (h : RankedHistory n) {s t : ℕ} (hs : s < n)
    (ht : t < n) {A B : Finset (Fin n)} (hA : A ∈ (partitionsOf h).getD s ∅)
    (hB : B ∈ (partitionsOf h).getD t ∅) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  rcases le_total s t with hst | hts
  · obtain ⟨C, hC, hAC⟩ := partitionsOf_subset_later h hst ht hA
    by_cases hCB : C = B
    · exact Or.inr (Or.inl (hCB ▸ hAC))
    · have hd := (partitionsOf_invar h t ht).2 hC hB hCB
      exact Or.inl (Disjoint.mono_left hAC hd)
  · obtain ⟨C, hC, hBC⟩ := partitionsOf_subset_later h hts hs hB
    by_cases hCA : C = A
    · exact Or.inr (Or.inr (hCA ▸ hBC))
    · have hd := (partitionsOf_invar h s hs).2 hA hC (Ne.symm hCA)
      exact Or.inl (Disjoint.mono_right hBC hd)

/-- Distinct cherries (2-leaf blocks) of a ranked history are pairwise disjoint. -/
private lemma cherries_pairwiseDisjoint {n : ℕ} (h : RankedHistory n) :
    ((blocksOfCard 2 (partitionsOf h) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro A hA B hB hAB
  obtain ⟨⟨s, hs, hAs⟩, hAc⟩ := (mem_blocksOfCard_iff h).1 (mem_coe.1 hA)
  obtain ⟨⟨t, ht, hBt⟩, hBc⟩ := (mem_blocksOfCard_iff h).1 (mem_coe.1 hB)
  rcases partitionsOf_laminar h hs ht hAs hBt with hd | hsub | hsub
  · exact hd
  · exact absurd (eq_of_subset_of_card_le hsub (by omega)) hAB
  · exact absurd (eq_of_subset_of_card_le hsub (by omega)).symm hAB

private lemma two_mul_cherries_le {n : ℕ} (h : RankedHistory n) : 2 * h.cherries ≤ n := by
  have hcard : ((blocksOfCard 2 (partitionsOf h)).biUnion id).card = 2 * h.cherries := by
    rw [card_biUnion (cherries_pairwiseDisjoint h)]
    simp only [id_eq]
    have hsum : ∑ B ∈ blocksOfCard 2 (partitionsOf h), B.card =
        ∑ _B ∈ blocksOfCard 2 (partitionsOf h), 2 :=
      sum_congr rfl fun B hB => ((mem_blocksOfCard_iff h).1 hB).2
    rw [hsum, sum_const, smul_eq_mul, mul_comm]
    rfl
  calc 2 * h.cherries = ((blocksOfCard 2 (partitionsOf h)).biUnion id).card := hcard.symm
    _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
    _ = n := card_fin n

private lemma cherries_le_pred {m : ℕ} (h : RankedHistory (m + 1)) : h.cherries ≤ m := by
  have h2 := two_mul_cherries_le h
  omega

/-! ### Part 2: `S_{m+1}` action on `RankedHistory (m + 1)` and surjectivity onto shapes -/

private lemma mem_mergeBlocks_aux {n : ℕ} (bs : List (Finset (Fin n))) {a b : ℕ}
    (ha : a < bs.length) (hb : b < bs.length) (hab : a < b) (hnodup : bs.Nodup)
    (hdisj : ∀ i (hi : i < bs.length), ∀ j (hj : j < bs.length), i ≠ j →
      Disjoint bs[i] bs[j])
    (hne : ∀ B ∈ bs, B.Nonempty) :
    (mergeBlocks bs a b).length = bs.length - 1 ∧
    (mergeBlocks bs a b).Nodup ∧
    (mergeBlocks bs a b).toFinset =
      insert (bs[a] ∪ bs[b]) ((bs.toFinset.erase bs[a]).erase bs[b]) := by
  have hmb : mergeBlocks bs a b = (bs.set a (bs[a] ∪ bs[b])).eraseIdx b := by
    unfold mergeBlocks
    rw [List.getD_eq_getElem bs ∅ ha, List.getD_eq_getElem bs ∅ hb]
  have hlen_set : (bs.set a (bs[a] ∪ bs[b])).length = bs.length := List.length_set
  have hlen : (mergeBlocks bs a b).length = bs.length - 1 := by
    rw [hmb, List.length_eraseIdx_of_lt (by rw [hlen_set]; exact hb), hlen_set]
  have hget : ∀ i (hi : i < (mergeBlocks bs a b).length),
      (mergeBlocks bs a b)[i] =
        if i = a then bs[a] ∪ bs[b]
        else if i < b then bs[i]
        else bs[i + 1]'(by omega) := by
    intro i hi
    have hi' : i < ((bs.set a (bs[a] ∪ bs[b])).eraseIdx b).length := by rwa [← hmb]
    have heq0 : (mergeBlocks bs a b)[i] = ((bs.set a (bs[a] ∪ bs[b])).eraseIdx b)[i]'hi' := by
      simp only [hmb]
    rw [heq0, List.getElem_eraseIdx]
    split_ifs with h1 h2 h3
    · subst h2
      rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm h2)]
    · omega
    · rw [List.getElem_set_ne (by omega)]
  have hunion_not : bs[a] ∪ bs[b] ∉ bs := by
    intro hm
    rw [List.mem_iff_getElem] at hm
    obtain ⟨k, hk, heq⟩ := hm
    have hka : k ≠ a := by
      intro h; subst h
      obtain ⟨y, hy⟩ := hne bs[b] (List.getElem_mem hb)
      have : y ∈ bs[k] := heq ▸ mem_union_right _ hy
      exact disjoint_left.1 (hdisj k hk b hb hab.ne) this hy
    obtain ⟨x, hx⟩ := hne bs[a] (List.getElem_mem ha)
    have : x ∈ bs[k] := heq ▸ mem_union_left _ hx
    exact disjoint_left.1 (hdisj k hk a ha hka) this hx
  have hnodup' : (mergeBlocks bs a b).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    simp only [Fin.mk.injEq]
    rw [hget i hi, hget j hj] at heq
    split_ifs at heq with h1 h2 h3 h4 h5
    · omega
    · exact absurd (heq ▸ List.getElem_mem (by omega)) hunion_not
    · exact absurd (heq ▸ List.getElem_mem (by omega)) hunion_not
    · exact absurd (heq.symm ▸ List.getElem_mem (by omega)) hunion_not
    · exact (hnodup.getElem_inj_iff).1 heq
    · have := (hnodup.getElem_inj_iff).1 heq; omega
    · exact absurd (heq.symm ▸ List.getElem_mem (by omega)) hunion_not
    · have := (hnodup.getElem_inj_iff).1 heq; omega
    · have := (hnodup.getElem_inj_iff).1 heq; omega
  have hfin : (mergeBlocks bs a b).toFinset =
      insert (bs[a] ∪ bs[b]) ((bs.toFinset.erase bs[a]).erase bs[b]) := by
    ext B
    simp only [List.mem_toFinset, mem_insert, mem_erase, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hget i hi]
      split_ifs with h1 h2
      · exact Or.inl rfl
      · refine Or.inr ⟨fun h => ?_, fun h => ?_, i, by omega, rfl⟩
        · have := (hnodup.getElem_inj_iff).1 h; omega
        · have := (hnodup.getElem_inj_iff).1 h; omega
      · refine Or.inr ⟨fun h => ?_, fun h => ?_, i + 1, by omega, rfl⟩
        · have := (hnodup.getElem_inj_iff).1 h; omega
        · have := (hnodup.getElem_inj_iff).1 h; omega
    · rintro (rfl | ⟨hBb, hBa, k, hk, rfl⟩)
      · refine ⟨a, by omega, ?_⟩
        rw [hget a (by omega)]
        simp
      · have hkb : k ≠ b := fun h => hBb (by subst h; rfl)
        have hka : k ≠ a := fun h => hBa (by subst h; rfl)
        rcases lt_or_gt_of_ne hkb with hlt | hgt
        · refine ⟨k, by omega, ?_⟩
          rw [hget k (by omega)]
          simp [hka, hlt]
        · refine ⟨k - 1, by omega, ?_⟩
          rw [hget (k - 1) (by omega)]
          have h1 : k - 1 ≠ a := by omega
          have h2 : ¬ k - 1 < b := by omega
          simp only [h1, h2, ↓reduceIte]
          congr 1; omega
  exact ⟨hlen, hnodup', hfin⟩

/-- Every isochronous `LabeledRankedHistory (m + 1) 1` arises as `partitionsOf h` for some
`h : RankedHistory (m + 1)`. -/
private lemma exists_rankedHistory_of_labeledRankedHistory {m : ℕ}
    (H : LabeledRankedHistory (m + 1) 1) :
    ∃ h : RankedHistory (m + 1), partitionsOf h = H.lineages := by
  have hlenH : H.lineages.length = m + 1 := by
    have := H.length_lineages; omega
  have hcard : ∀ t < m + 1, (H.lineages.getD t ∅).card = m + 1 - t :=
    fun t ht => H.card_lineages_of_isochronous ht
  have hinit : H.lineages.getD 0 ∅ = (univ : Finset (Fin (m + 1))).image ({·}) := by
    obtain ⟨A, -, hA⟩ := H.initial
    have hcA : A.card = m + 1 := by
      have h1 := hcard 0 (Nat.zero_lt_succ m)
      rw [hA, card_image_of_injective _ singleton_injective] at h1
      omega
    have hAu : A = univ := eq_univ_of_card A (by simpa using hcA)
    rw [hA, hAu]
  have hcoal : ∀ t < m,
      IsCoalescence (H.lineages.getD t ∅) (H.lineages.getD (t + 1) ∅) := by
    intro t ht
    rcases H.step t (by omega) with hc | hs
    · exact hc
    · exfalso
      obtain ⟨A, hAne, hdisj, hEq⟩ := hs
      have hc1 := hcard t (by omega)
      have hc2 := hcard (t + 1) (by omega)
      have hsub : H.lineages.getD t ∅ ⊆ H.lineages.getD (t + 1) ∅ := by
        rw [hEq]; exact subset_union_left
      have := card_le_card hsub
      omega
  have hinvar : ∀ t < m + 1,
      (∀ B ∈ H.lineages.getD t ∅, B.Nonempty) ∧
      ((H.lineages.getD t ∅ : Finset (Finset (Fin (m + 1)))) :
        Set (Finset (Fin (m + 1)))).PairwiseDisjoint id := by
    intro t ht
    induction t with
    | zero =>
      rw [hinit]
      constructor
      · intro B hB; obtain ⟨a, -, rfl⟩ := mem_image.1 hB; exact singleton_nonempty a
      · intro A hA B hB hAB
        simp only [mem_coe, mem_image, mem_univ, true_and] at hA hB
        obtain ⟨a, rfl⟩ := hA; obtain ⟨b, rfl⟩ := hB
        exact disjoint_singleton.2 fun hab => hAB (congrArg _ hab)
    | succ t ih =>
      obtain ⟨hne, hd⟩ := ih (by omega)
      exact ⟨isCoalescence_nonempty (hcoal t (by omega)) hne,
        isCoalescence_pairwiseDisjoint (hcoal t (by omega)) hd⟩
  -- Build partial history `(i : Fin t) → LineagePair (m + 1 - i)` by recursion on `t ≤ m`
  have hbuild : ∀ t ≤ m, ∃ f : (i : Fin t) → LineagePair (m + 1 - i),
      let bs := (List.finRange t).foldl
        (fun l i =>
          let s := (f i).1.map Fin.valEmbedding
          mergeBlocks l (s.min.getD 0) (s.max.getD 0))
        ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1))))
      bs.length = m + 1 - t ∧ bs.Nodup ∧ bs.toFinset = H.lineages.getD t ∅ ∧
      ∀ (k : ℕ) (hk : k ≤ t),
        ((List.finRange k).foldl
          (fun l i =>
            let s := (f ⟨i.1, by have := i.2; omega⟩).1.map Fin.valEmbedding
            mergeBlocks l (s.min.getD 0) (s.max.getD 0))
          ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1))))).toFinset =
          H.lineages.getD k ∅ := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_, ?_⟩
      · simp
      · exact (List.nodup_finRange (m + 1)).map singleton_injective
      · rw [hinit]; ext B; simp [eq_comm]
      · intro k hk
        obtain rfl : k = 0 := by omega
        rw [hinit]; ext B; simp [eq_comm]
    | succ t ih =>
      obtain ⟨f, hlen, hnodup, hfin, hprev⟩ := ih (by omega)
      set bs := (List.finRange t).foldl
        (fun l i =>
          let s := (f i).1.map Fin.valEmbedding
          mergeBlocks l (s.min.getD 0) (s.max.getD 0))
        ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1))))
      obtain ⟨X, hX, Y, hY, hXY, hS'⟩ := hcoal t (by omega)
      rw [← hfin, List.mem_toFinset, List.mem_iff_getElem] at hX hY
      obtain ⟨i, hi, rfl⟩ := hX
      obtain ⟨j, hj, rfl⟩ := hY
      have hij : i ≠ j := fun h => hXY (by subst h; rfl)
      set a := min i j
      set b := max i j
      have ha : a < bs.length := min_lt_iff.2 (Or.inl hi)
      have hb : b < bs.length := max_lt hi hj
      have hab : a < b := by
        rcases lt_or_gt_of_ne hij with h | h
        · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
        · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
      have hpair_set : (bs[a] = bs[i] ∧ bs[b] = bs[j]) ∨ (bs[a] = bs[j] ∧ bs[b] = bs[i]) := by
        rcases lt_or_gt_of_ne hij with h | h
        · left; simp [a, b, min_eq_left h.le, max_eq_right h.le]
        · right; simp [a, b, min_eq_right h.le, max_eq_left h.le]
      let p : LineagePair (m + 1 - t) :=
        ⟨{⟨a, by omega⟩, ⟨b, by omega⟩}, card_pair (by intro h; simp [Fin.ext_iff] at h; omega)⟩
      have hp_min : (p.1.map Fin.valEmbedding).min.getD 0 = a := by
        have hmap : p.1.map Fin.valEmbedding = {a, b} := by ext x; simp [p]
        have hmin : ({a, b} : Finset ℕ).min = ↑a := by
          rw [min_insert, min_singleton]
          exact min_eq_left (WithTop.coe_le_coe.2 hab.le)
        rw [hmap, hmin]; rfl
      have hp_max : (p.1.map Fin.valEmbedding).max.getD 0 = b := by
        have hmap : p.1.map Fin.valEmbedding = {a, b} := by ext x; simp [p]
        have hmax : ({a, b} : Finset ℕ).max = ↑b := by
          rw [max_insert, max_singleton]
          exact max_eq_right (WithBot.coe_le_coe.2 hab.le)
        rw [hmap, hmax]; rfl
      let f' : (k : Fin (t + 1)) → LineagePair (m + 1 - k) := fun k =>
        if hk : k.1 < t then f ⟨k.1, hk⟩ else cast (by congr 1; omega) p
      have hfold_step : ∀ (k : ℕ) (hk : k ≤ t),
          (List.finRange k).foldl
            (fun l i =>
              let s := (f' ⟨i.1, by have := i.2; omega⟩).1.map Fin.valEmbedding
              mergeBlocks l (s.min.getD 0) (s.max.getD 0))
            ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1)))) =
          (List.finRange k).foldl
            (fun l i =>
              let s := (f ⟨i.1, by have := i.2; omega⟩).1.map Fin.valEmbedding
              mergeBlocks l (s.min.getD 0) (s.max.getD 0))
            ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1)))) := by
        intro k hk
        suffices ∀ (L : List (Fin k)) (init : List (Finset (Fin (m + 1)))),
            L.foldl
              (fun l i =>
                let s := (f' ⟨i.1, by have := i.2; omega⟩).1.map Fin.valEmbedding
                mergeBlocks l (s.min.getD 0) (s.max.getD 0)) init =
            L.foldl
              (fun l i =>
                let s := (f ⟨i.1, by have := i.2; omega⟩).1.map Fin.valEmbedding
                mergeBlocks l (s.min.getD 0) (s.max.getD 0)) init from this _ _
        intro L
        induction L with
        | nil => intro _; rfl
        | cons x L ihL =>
          intro init
          have hx : x.1 < t := by have := x.2; omega
          simp only [List.foldl_cons, f', hx, ↓reduceDIte]
          exact ihL _
      have hfold_succ :
          (List.finRange (t + 1)).foldl
            (fun l i =>
              let s := (f' i).1.map Fin.valEmbedding
              mergeBlocks l (s.min.getD 0) (s.max.getD 0))
            ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1)))) =
          mergeBlocks bs a b := by
        rw [List.finRange_succ_last (n := t), List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        have h1 : (List.finRange t).foldl
            (fun l i =>
              let s := (f' i.castSucc).1.map Fin.valEmbedding
              mergeBlocks l (s.min.getD 0) (s.max.getD 0))
            ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1)))) = bs := by
          simpa [bs, Fin.castSucc, Fin.castAdd, Fin.castLE] using hfold_step t le_rfl
        rw [h1]
        have hlast : f' (Fin.last t) = p := by simp [f']
        rw [hlast]
        dsimp only
        rw [hp_min, hp_max]
      obtain ⟨hneH, hdH⟩ := hinvar t (by omega)
      have hdisj_bs : ∀ u (hu : u < bs.length), ∀ v (hv : v < bs.length), u ≠ v →
          Disjoint bs[u] bs[v] := by
        intro u hu v hv huv
        exact hdH (hfin ▸ List.mem_toFinset.2 (List.getElem_mem hu))
          (hfin ▸ List.mem_toFinset.2 (List.getElem_mem hv))
          fun heq => huv ((hnodup.getElem_inj_iff).1 heq)
      have hne_bs : ∀ B ∈ bs, B.Nonempty := fun B hB =>
        hneH B (hfin ▸ List.mem_toFinset.2 hB)
      obtain ⟨hlen', hnodup', hfin'⟩ :=
        mem_mergeBlocks_aux bs ha hb hab hnodup hdisj_bs hne_bs
      have hfin_eq : (mergeBlocks bs a b).toFinset = H.lineages.getD (t + 1) ∅ := by
        rw [hfin', hfin, hS']
        rcases hpair_set with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, union_comm, erase_right_comm]
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · rw [hfold_succ]; omega
      · rw [hfold_succ]; exact hnodup'
      · rw [hfold_succ]; exact hfin_eq
      · intro k hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · rw [hfold_succ]; exact hfin_eq
        · rw [hfold_step k (by omega)]
          exact hprev k (by omega)
  obtain ⟨f, -, -, -, hall⟩ := hbuild m le_rfl
  let h : RankedHistory (m + 1) := f
  refine ⟨h, List.ext_getElem (by rw [length_partitionsOf, hlenH]) fun k hk1 hk2 => ?_⟩
  rw [length_partitionsOf] at hk1
  rw [← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; exact hk1),
    ← List.getD_eq_getElem _ ∅ hk2]
  have hpart : (partitionsOf h).getD k ∅ = (blocksAfter h k).toFinset := by
    simp [partitionsOf, blocksOf, hk1]
  rw [hpart, ← hall k (by omega)]
  congr 1
  unfold blocksAfter
  have htake : (List.finRange m).take k =
      (List.finRange k).map (fun i => ⟨i.1, by have := i.2; omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp
  change ((List.finRange m).take k).foldl
      (fun bs i =>
        let s := (f i).1.map Fin.valEmbedding
        mergeBlocks bs (s.min.getD 0) (s.max.getD 0))
      ((List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1)))) = _
  rw [htake, List.foldl_map]

/-- Relabeling leaves of a `RankedHistory (m + 1)` by `σ : Equiv.Perm (Fin (m + 1))`. -/
private noncomputable def permAct {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (h : RankedHistory (m + 1)) : RankedHistory (m + 1) :=
  Classical.choose (exists_rankedHistory_of_labeledRankedHistory
    { lineages := (partitionsOf h).map (σ • ·)
      length_lineages := by simp [length_partitionsOf]
      initial := ⟨univ, univ_nonempty, by
        rw [List.getD_eq_getElem _ ∅ (by simp [length_partitionsOf]), List.getElem_map,
          ← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega),
          partitionsOf_getD_zero]
        ext B
        simp only [mem_smul_finset, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨σ a, by simp⟩
        · rintro ⟨a, rfl⟩
          exact ⟨{σ⁻¹ a}, ⟨σ⁻¹ a, rfl⟩, by simp⟩⟩
      step := fun t ht => Or.inl <| by
        have ht' : t + 1 < m + 1 := by omega
        rw [List.getD_eq_getElem _ ∅ (by simp [length_partitionsOf]; omega), List.getElem_map,
          List.getD_eq_getElem _ ∅ (by simp [length_partitionsOf]; omega), List.getElem_map,
          ← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega),
          ← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega)]
        obtain ⟨X, hX, Y, hY, hXY, hS'⟩ := partitionsOf_getD_succ h ht'
        refine ⟨σ • X, smul_mem_smul_finset hX, σ • Y, smul_mem_smul_finset hY,
          fun heq => hXY (smul_left_cancel σ heq), ?_⟩
        rw [hS', smul_finset_insert, smul_finset_union]
        congr 1
        simp only [erase_eq, smul_finset_sdiff, smul_finset_singleton]
      root := by
        rw [List.getD_eq_getElem _ ∅ (by simp [length_partitionsOf]), List.getElem_map,
          ← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega),
          show m + 1 + 1 - 2 = (m + 1) - 1 by omega, partitionsOf_getD_pred h (by omega),
          smul_finset_singleton, smul_finset_univ] })

private lemma partitionsOf_permAct {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (h : RankedHistory (m + 1)) :
    partitionsOf (permAct σ h) = (partitionsOf h).map (σ • ·) :=
  Classical.choose_spec (exists_rankedHistory_of_labeledRankedHistory _)

private lemma permAct_one {m : ℕ} (h : RankedHistory (m + 1)) :
    permAct 1 h = h := by
  apply partitionsOf_injective
  rw [partitionsOf_permAct]
  simp

private lemma permAct_mul {m : ℕ} (σ τ : Equiv.Perm (Fin (m + 1)))
    (h : RankedHistory (m + 1)) :
    permAct (σ * τ) h = permAct σ (permAct τ h) := by
  apply partitionsOf_injective
  rw [partitionsOf_permAct, partitionsOf_permAct, partitionsOf_permAct, List.map_map]
  refine List.map_congr_left fun S _ => ?_
  simp [mul_smul]

private lemma permAct_bijective {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Function.Bijective (permAct σ : RankedHistory (m + 1) → RankedHistory (m + 1)) := by
  refine ⟨fun h₁ h₂ heq => ?_, fun h =>
    ⟨permAct σ⁻¹ h, by rw [← permAct_mul, mul_inv_cancel, permAct_one]⟩⟩
  have h1 := congrArg (permAct σ⁻¹) heq
  rwa [← permAct_mul, ← permAct_mul, inv_mul_cancel, permAct_one, permAct_one] at h1

private lemma cherries_permAct {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (h : RankedHistory (m + 1)) :
    (permAct σ h).cherries = h.cherries := by
  simp only [RankedHistory.cherries, historyBlockCount, partitionsOf_permAct,
    blocksOfCard_relabel, card_smul_finset]

private lemma rankedTreeShape_surjective (m : ℕ) :
    Function.Surjective (RankedHistory.rankedTreeShape (n := m)) := by
  intro t
  induction t using Quotient.inductionOn with
  | h H =>
    obtain ⟨h, hh⟩ := exists_rankedHistory_of_labeledRankedHistory H
    refine ⟨h, Quotient.sound ⟨1, ?_⟩⟩
    change (partitionsOf h).map ((1 : Equiv.Perm (Fin (m + 1))) • ·) = H.lineages
    simpa using hh

private lemma rankedTreeShape_eq_iff {m : ℕ} (h₁ h₂ : RankedHistory (m + 1)) :
    h₁.rankedTreeShape = h₂.rankedTreeShape ↔
      ∃ σ : Equiv.Perm (Fin (m + 1)), (partitionsOf h₁).map (σ • ·) = partitionsOf h₂ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-! ### Part 3: Stabilizer of a history has size `2 ^ h.cherries` -/

/-- A leaf permutation fixes `h` iff it stabilizes every cherry as a set and fixes every leaf
outside all cherries pointwise. -/
private lemma permAct_eq_self_iff {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (h : RankedHistory (m + 1)) :
    permAct σ h = h ↔
      (∀ B ∈ blocksOfCard 2 (partitionsOf h), σ • B = B) ∧
      (∀ a : Fin (m + 1), (∀ B ∈ blocksOfCard 2 (partitionsOf h), a ∉ B) → σ a = a) := by
  have hfix_iff : permAct σ h = h ↔
      ∀ t < m + 1, σ • (partitionsOf h).getD t ∅ = (partitionsOf h).getD t ∅ := by
    constructor
    · intro heq t ht
      have h1 := congrArg (fun L => L.getD t ∅)
        (partitionsOf_permAct σ h ▸ congrArg partitionsOf heq)
      have ht' : t < (partitionsOf h).length := by rw [length_partitionsOf]; exact ht
      rw [List.getD_eq_getElem _ ∅ (by simp [ht']), List.getElem_map,
        ← List.getD_eq_getElem _ ∅ ht'] at h1
      exact h1
    · intro hall
      apply partitionsOf_injective
      rw [partitionsOf_permAct]
      refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
      rw [List.length_map, length_partitionsOf] at ht1
      rw [List.getElem_map, ← List.getD_eq_getElem _ ∅ ht2]
      exact hall t ht1
  rw [hfix_iff]
  constructor
  · intro hfix
    have hstep_fix : ∀ t < m, ∀ X Y,
        X ∈ (partitionsOf h).getD t ∅ → Y ∈ (partitionsOf h).getD t ∅ → X ≠ Y →
        (partitionsOf h).getD (t + 1) ∅ =
          insert (X ∪ Y) ((((partitionsOf h).getD t ∅).erase X).erase Y) →
        σ • (X ∪ Y) = X ∪ Y ∧ σ • ({X, Y} : Finset (Finset (Fin (m + 1)))) = {X, Y} := by
      intro t ht X Y hX hY hXY hS'
      obtain ⟨hne, hd⟩ := partitionsOf_invar h t (by omega)
      obtain ⟨hsd1, hsd2⟩ := isCoalescence_sdiff hne hd hX hY hXY
      have hs1 : σ • ((partitionsOf h).getD t ∅ \ (partitionsOf h).getD (t + 1) ∅) =
          (partitionsOf h).getD t ∅ \ (partitionsOf h).getD (t + 1) ∅ := by
        rw [smul_finset_sdiff, hfix t (by omega), hfix (t + 1) (by omega)]
      have hs2 : σ • ((partitionsOf h).getD (t + 1) ∅ \ (partitionsOf h).getD t ∅) =
          (partitionsOf h).getD (t + 1) ∅ \ (partitionsOf h).getD t ∅ := by
        rw [smul_finset_sdiff, hfix t (by omega), hfix (t + 1) (by omega)]
      rw [hS'] at hs1 hs2
      rw [hsd1] at hs1
      rw [hsd2, smul_finset_singleton, singleton_inj] at hs2
      exact ⟨hs2, hs1⟩
    constructor
    · intro B hB
      obtain ⟨⟨t, ht, hBt⟩, hBc⟩ := (mem_blocksOfCard_iff h).1 hB
      -- `t` is ≥ 1 since rank 0 has only singletons; take the smallest `t` where `B` appears
      induction t with
      | zero =>
        rw [partitionsOf_getD_zero] at hBt
        obtain ⟨a, -, rfl⟩ := mem_image.1 hBt
        simp at hBc
      | succ t ih =>
        by_cases hprev : B ∈ (partitionsOf h).getD t ∅
        · exact ih (by omega) hprev
        · obtain ⟨X, hX, Y, hY, hXY, hS'⟩ := partitionsOf_getD_succ h ht
          rw [hS', mem_insert, mem_erase, mem_erase] at hBt
          rcases hBt with rfl | ⟨-, -, hBt'⟩
          · exact (hstep_fix t (by omega) X Y hX hY hXY hS').1
          · exact absurd hBt' hprev
    · intro a ha
      -- If `m = 0`, `Fin 1` has only 1 element, so `σ a = a` trivially
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Fin.ext (by omega)
      -- Otherwise, `{a}` is at rank 0 and not at rank `m` (since `{univ}` has card `m + 1 ≥ 2`)
      have h0 : ({a} : Finset (Fin (m + 1))) ∈ (partitionsOf h).getD 0 ∅ := by
        rw [partitionsOf_getD_zero]; exact mem_image_of_mem _ (mem_univ a)
      have hm_not : ({a} : Finset (Fin (m + 1))) ∉ (partitionsOf h).getD m ∅ := by
        have hpred := partitionsOf_getD_pred h (Nat.succ_ne_zero m)
        simp only [Nat.add_sub_cancel] at hpred
        rw [hpred, mem_singleton]
        intro heq
        have hc := congrArg Finset.card heq
        simp at hc
        omega
      -- Find the first `t < m` where `{a} ∈ S_t` and `{a} ∉ S_{t+1}`
      have hex : ∃ t < m, ({a} : Finset (Fin (m + 1))) ∈ (partitionsOf h).getD t ∅ ∧
          ({a} : Finset (Fin (m + 1))) ∉ (partitionsOf h).getD (t + 1) ∅ := by
        by_contra hall
        push Not at hall
        have : ∀ t ≤ m, ({a} : Finset (Fin (m + 1))) ∈ (partitionsOf h).getD t ∅ := by
          intro t ht
          induction t with
          | zero => exact h0
          | succ t ih => exact hall t (by omega) (ih (by omega))
        exact hm_not (this m le_rfl)
      obtain ⟨t, ht, ha_t, ha_next⟩ := hex
      obtain ⟨X, hX, Y, hY, hXY, hS'⟩ := partitionsOf_getD_succ h (show t + 1 < m + 1 by omega)
      have hXY_mem : ({a} : Finset (Fin (m + 1))) = X ∨ ({a} : Finset (Fin (m + 1))) = Y := by
        by_contra hne
        push Not at hne
        exact ha_next (hS' ▸ mem_insert_of_mem (mem_erase.2 ⟨hne.2, mem_erase.2 ⟨hne.1, ha_t⟩⟩))
      obtain ⟨-, hpair_fix⟩ := hstep_fix t ht X Y hX hY hXY hS'
      obtain ⟨hne, hd⟩ := partitionsOf_invar h t (by omega)
      have hcard_other : ∀ Z ∈ ({X, Y} : Finset (Finset (Fin (m + 1)))),
          Z ≠ {a} → 2 ≤ Z.card := by
        intro Z hZ hZa
        have hZmem : Z ∈ (partitionsOf h).getD t ∅ := by
          simp only [mem_insert, mem_singleton] at hZ
          rcases hZ with rfl | rfl
          · exact hX
          · exact hY
        have hZpos : 1 ≤ Z.card := (hne Z hZmem).card_pos
        by_contra hlt
        have hZ1 : Z.card = 1 := by omega
        have hXY_eq : X ∪ Y = {a} ∪ Z := by
          simp only [mem_insert, mem_singleton] at hZ
          rcases hXY_mem with rfl | rfl <;> rcases hZ with rfl | rfl
          · exact absurd rfl hZa
          · rfl
          · exact union_comm _ _
          · exact absurd rfl hZa
        have hdisj_aZ : Disjoint ({a} : Finset (Fin (m + 1))) Z :=
          hd ha_t hZmem hZa.symm
        have hcard2 : (X ∪ Y).card = 2 := by
          rw [hXY_eq, card_union_of_disjoint hdisj_aZ, card_singleton, hZ1]
        have hmem_ch : X ∪ Y ∈ blocksOfCard 2 (partitionsOf h) :=
          (mem_blocksOfCard_iff h).2 ⟨⟨t + 1, by omega, hS' ▸ mem_insert_self _ _⟩, hcard2⟩
        exact ha (X ∪ Y) hmem_ch (hXY_eq ▸ mem_union_left Z (mem_singleton_self a))
      have hsmul_mem :
          σ • ({a} : Finset (Fin (m + 1))) ∈ ({X, Y} : Finset (Finset (Fin (m + 1)))) := by
        rw [← hpair_fix]
        refine smul_mem_smul_finset ?_
        rcases hXY_mem with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      have hsmul_eq : σ • ({a} : Finset (Fin (m + 1))) = {a} := by
        by_contra hne'
        have h2 := hcard_other _ hsmul_mem hne'
        rw [card_smul_finset, card_singleton] at h2
        omega
      rw [smul_finset_singleton, singleton_inj] at hsmul_eq
      exact hsmul_eq
  · rintro ⟨hch, hnonch⟩
    -- Prove by induction on `t` that `σ • S_t = S_t` and `σ` fixes every block of size `≥ 2`
    have hstrong : ∀ t < m + 1,
        σ • (partitionsOf h).getD t ∅ = (partitionsOf h).getD t ∅ ∧
        ∀ B ∈ (partitionsOf h).getD t ∅, 2 ≤ B.card → σ • B = B := by
      intro t ht
      induction t with
      | zero =>
        rw [partitionsOf_getD_zero]
        refine ⟨?_, fun B hB hc => ?_⟩
        · ext B
          simp only [mem_smul_finset, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨σ a, by simp⟩
          · rintro ⟨a, rfl⟩; exact ⟨{σ⁻¹ a}, ⟨σ⁻¹ a, rfl⟩, by simp⟩
        · obtain ⟨a, -, rfl⟩ := mem_image.1 hB
          simp at hc
      | succ t ih =>
        obtain ⟨hSt, hge2⟩ := ih (by omega)
        obtain ⟨X, hX, Y, hY, hXY, hS'⟩ := partitionsOf_getD_succ h ht
        obtain ⟨hne, hd⟩ := partitionsOf_invar h t (by omega)
        have hXpos : 1 ≤ X.card := (hne X hX).card_pos
        have hYpos : 1 ≤ Y.card := (hne Y hY).card_pos
        have hdisj : Disjoint X Y := hd hX hY hXY
        have hXY_card : (X ∪ Y).card = X.card + Y.card := card_union_of_disjoint hdisj
        have hfix_union_pair : σ • (X ∪ Y) = X ∪ Y ∧
            σ • ({X, Y} : Finset (Finset (Fin (m + 1)))) = {X, Y} := by
          by_cases hX1 : X.card = 1
          · by_cases hY1 : Y.card = 1
            · -- `X ∪ Y` is a cherry!
              have hch_mem : X ∪ Y ∈ blocksOfCard 2 (partitionsOf h) :=
                (mem_blocksOfCard_iff h).2 ⟨⟨t + 1, ht, hS' ▸ mem_insert_self _ _⟩, by omega⟩
              have hU := hch (X ∪ Y) hch_mem
              obtain ⟨x, rfl⟩ := card_eq_one.1 hX1
              obtain ⟨y, rfl⟩ := card_eq_one.1 hY1
              have hxy : x ≠ y := fun h => hXY (by subst h; rfl)
              have hσx : σ x = x ∨ σ x = y := by
                have : σ x ∈ ({x} ∪ {y} : Finset (Fin (m + 1))) :=
                  hU ▸ smul_mem_smul_finset (mem_union_left _ (mem_singleton_self x))
                simpa using this
              have hσy : σ y = x ∨ σ y = y := by
                have : σ y ∈ ({x} ∪ {y} : Finset (Fin (m + 1))) :=
                  hU ▸ smul_mem_smul_finset (mem_union_right _ (mem_singleton_self y))
                simpa using this
              refine ⟨hU, ?_⟩
              rcases hσx with hx | hx <;> rcases hσy with hy | hy
              · exact absurd (σ.injective (hx.trans hy.symm)) hxy
              · simp [smul_finset_insert, smul_finset_singleton, hx, hy]
              · simp [smul_finset_insert, smul_finset_singleton, hx, hy, pair_comm]
              · exact absurd (σ.injective (hx.trans hy.symm)) hxy
            · -- `X = {x}` and `|Y| ≥ 2`: `x` cannot be in any cherry
              obtain ⟨x, rfl⟩ := card_eq_one.1 hX1
              have hx_noch : ∀ B ∈ blocksOfCard 2 (partitionsOf h), x ∉ B := by
                intro B hB hxB
                obtain ⟨⟨s, hs, hBs⟩, hBc⟩ := (mem_blocksOfCard_iff h).1 hB
                rcases le_or_gt s t with hst | hts
                · obtain ⟨C, hC, hBC⟩ := partitionsOf_subset_later h hst (by omega) hBs
                  have hCx : C = {x} := by
                    by_contra hneC
                    exact disjoint_left.1 (hd hC hX hneC) (hBC hxB) (mem_singleton_self x)
                  have := card_le_card (hCx ▸ hBC)
                  simp at this; omega
                · obtain ⟨C, hC, hXYC⟩ := partitionsOf_subset_later h (show t + 1 ≤ s by omega) hs
                    (hS' ▸ mem_insert_self _ _)
                  have hCB : C = B := by
                    by_contra hneC
                    exact disjoint_left.1 ((partitionsOf_invar h s hs).2 hC hBs hneC)
                      (hXYC (mem_union_left _ (mem_singleton_self x))) hxB
                  have := card_le_card (hCB ▸ hXYC)
                  omega
              have hσX : σ • ({x} : Finset (Fin (m + 1))) = {x} := by
                rw [smul_finset_singleton, Equiv.Perm.smul_def, hnonch x hx_noch]
              have hσY : σ • Y = Y := hge2 Y hY (by omega)
              exact ⟨by rw [smul_finset_union, hσX, hσY],
                by rw [smul_finset_insert, hσX, smul_finset_singleton, hσY]⟩
          · by_cases hY1 : Y.card = 1
            · -- `|X| ≥ 2` and `Y = {y}`: `y` cannot be in any cherry
              obtain ⟨y, rfl⟩ := card_eq_one.1 hY1
              have hy_noch : ∀ B ∈ blocksOfCard 2 (partitionsOf h), y ∉ B := by
                intro B hB hyB
                obtain ⟨⟨s, hs, hBs⟩, hBc⟩ := (mem_blocksOfCard_iff h).1 hB
                rcases le_or_gt s t with hst | hts
                · obtain ⟨C, hC, hBC⟩ := partitionsOf_subset_later h hst (by omega) hBs
                  have hCy : C = {y} := by
                    by_contra hneC
                    exact disjoint_left.1 (hd hC hY hneC) (hBC hyB) (mem_singleton_self y)
                  have := card_le_card (hCy ▸ hBC)
                  simp at this; omega
                · obtain ⟨C, hC, hXYC⟩ := partitionsOf_subset_later h (show t + 1 ≤ s by omega) hs
                    (hS' ▸ mem_insert_self _ _)
                  have hCB : C = B := by
                    by_contra hneC
                    exact disjoint_left.1 ((partitionsOf_invar h s hs).2 hC hBs hneC)
                      (hXYC (mem_union_right _ (mem_singleton_self y))) hyB
                  have := card_le_card (hCB ▸ hXYC)
                  omega
              have hσX : σ • X = X := hge2 X hX (by omega)
              have hσY : σ • ({y} : Finset (Fin (m + 1))) = {y} := by
                rw [smul_finset_singleton, Equiv.Perm.smul_def, hnonch y hy_noch]
              exact ⟨by rw [smul_finset_union, hσX, hσY],
                by rw [smul_finset_insert, hσX, smul_finset_singleton, hσY]⟩
            · -- `|X| ≥ 2` and `|Y| ≥ 2`
              have hσX : σ • X = X := hge2 X hX (by omega)
              have hσY : σ • Y = Y := hge2 Y hY (by omega)
              exact ⟨by rw [smul_finset_union, hσX, hσY],
                by simp [smul_finset_insert, smul_finset_singleton, hσX, hσY]⟩
        obtain ⟨hU, hP⟩ := hfix_union_pair
        have hS'_eq : (partitionsOf h).getD (t + 1) ∅ =
            insert (X ∪ Y) ((partitionsOf h).getD t ∅ \ {X, Y}) := by
          rw [hS']; ext B; simp [mem_insert, mem_erase, mem_sdiff, mem_singleton]; tauto
        refine ⟨?_, fun B hB hc => ?_⟩
        · rw [hS'_eq, smul_finset_insert, hU, smul_finset_sdiff, hSt, hP]
        · rw [hS', mem_insert, mem_erase, mem_erase] at hB
          rcases hB with rfl | ⟨-, -, hBt⟩
          · exact hU
          · exact hge2 B hBt hc
    exact fun t ht => (hstrong t ht).1

/-- The number of permutations stabilizing a collection of `k` pairwise disjoint 2-element
subsets and fixing everything outside them is `2 ^ k`. -/
private lemma card_perm_stabilizing_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Finset α)) (h2 : ∀ B ∈ C, B.card = 2)
    (hd : (C : Set (Finset α)).PairwiseDisjoint id) :
    Fintype.card {σ : Equiv.Perm α //
      (∀ B ∈ C, σ • B = B) ∧ (∀ a : α, (∀ B ∈ C, a ∉ B) → σ a = a)} = 2 ^ C.card := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero]
    refine Fintype.card_eq_one_iff.2 ⟨⟨1, by simp⟩, fun ⟨σ, _, hfix⟩ => ?_⟩
    ext a; exact hfix a (by simp)
  | insert B C hBC ih =>
    have h2' : ∀ D ∈ C, D.card = 2 := fun D hD => h2 D (mem_insert_of_mem hD)
    have hd' : (C : Set (Finset α)).PairwiseDisjoint id :=
      hd.subset (by intro D hD; exact mem_coe.2 (mem_insert_of_mem (mem_coe.1 hD)))
    have hB2 : B.card = 2 := h2 B (mem_insert_self B C)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hB2
    have hdisjC : ∀ D ∈ C, x ∉ D ∧ y ∉ D := fun D hD => by
      have hdisj := hd (mem_coe.2 (mem_insert_self _ _)) (mem_coe.2 (mem_insert_of_mem hD))
        (fun h => hBC (h ▸ hD))
      exact ⟨fun hx => disjoint_left.1 hdisj (mem_insert_self x {y}) hx,
        fun hy => disjoint_left.1 hdisj (mem_insert_of_mem (mem_singleton_self y)) hy⟩
    let SubInsert := {σ : Equiv.Perm α //
      (∀ D ∈ insert ({x, y} : Finset α) C, σ • D = D) ∧
      (∀ a : α, (∀ D ∈ insert ({x, y} : Finset α) C, a ∉ D) → σ a = a)}
    let SubC := {σ : Equiv.Perm α //
      (∀ D ∈ C, σ • D = D) ∧ (∀ a : α, (∀ D ∈ C, a ∉ D) → σ a = a)}
    let toF : SubInsert → Bool × SubC := fun ⟨σ, h1, h2⟩ =>
      let b : Bool := decide (σ x = y)
      let τ : Equiv.Perm α := if b then Equiv.swap x y * σ else σ
      have hσxy : σ • ({x, y} : Finset α) = {x, y} := h1 _ (mem_insert_self _ _)
      have hσx : σ x = x ∨ σ x = y := by
        have : σ x ∈ ({x, y} : Finset α) := hσxy ▸ smul_mem_smul_finset (mem_insert_self x {y})
        simpa using this
      have hσy : σ y = x ∨ σ y = y := by
        have : σ y ∈ ({x, y} : Finset α) :=
          hσxy ▸ smul_mem_smul_finset (mem_insert_of_mem (mem_singleton_self y))
        simpa using this
      have hτx : τ x = x := by
        simp only [τ, b]
        split_ifs with h
        · rw [Equiv.Perm.mul_apply, of_decide_eq_true h, Equiv.swap_apply_right]
        · rcases hσx with hx | hx
          · exact hx
          · exact absurd (decide_eq_true hx) h
      have hτy : τ y = y := by
        simp only [τ, b]
        split_ifs with h
        · have hxy' : σ y = x := by
            rcases hσy with hy | hy
            · exact hy
            · exact absurd (σ.injective ((of_decide_eq_true h).trans hy.symm)) hxy
          rw [Equiv.Perm.mul_apply, hxy', Equiv.swap_apply_left]
        · rcases hσy with hy | hy
          · exfalso
            rcases hσx with hx | hx
            · exact hxy (σ.injective (hx.trans hy.symm))
            · exact h (decide_eq_true hx)
          · exact hy
      have hτ_other : ∀ a : α, a ≠ x → a ≠ y → τ a = σ a := fun a hax hay => by
        simp only [τ]
        split_ifs
        · rw [Equiv.Perm.mul_apply]
          have h1' : σ a ≠ x := fun heq => by
            rcases hσx with hx | hx
            · exact hax (σ.injective (heq.trans hx.symm))
            · rcases hσy with hy | hy
              · exact hay (σ.injective (heq.trans hy.symm))
              · exact hxy (σ.injective (hx.trans hy.symm))
          have h2' : σ a ≠ y := fun heq => by
            rcases hσx with hx | hx
            · rcases hσy with hy | hy
              · exact hxy (σ.injective (hx.trans hy.symm))
              · exact hay (σ.injective (heq.trans hy.symm))
            · exact hax (σ.injective (heq.trans hx.symm))
          exact Equiv.swap_apply_of_ne_of_ne h1' h2'
        · rfl
      (b, ⟨τ, fun D hD => by
        have hD' : σ • D = D := h1 D (mem_insert_of_mem hD)
        conv_rhs => rw [← hD']
        ext a
        simp only [mem_smul_finset]
        constructor
        · rintro ⟨c, hc, rfl⟩
          have hcx : c ≠ x := fun heq => (hdisjC D hD).1 (heq ▸ hc)
          have hcy : c ≠ y := fun heq => (hdisjC D hD).2 (heq ▸ hc)
          exact ⟨c, hc, (hτ_other c hcx hcy).symm⟩
        · rintro ⟨c, hc, rfl⟩
          have hcx : c ≠ x := fun heq => (hdisjC D hD).1 (heq ▸ hc)
          have hcy : c ≠ y := fun heq => (hdisjC D hD).2 (heq ▸ hc)
          exact ⟨c, hc, hτ_other c hcx hcy⟩,
        fun a ha => by
          by_cases hax : a = x
          · subst hax; exact hτx
          · by_cases hay : a = y
            · subst hay; exact hτy
            · rw [hτ_other a hax hay]
              exact h2 a fun D hD => by
                simp only [mem_insert] at hD
                rcases hD with rfl | hDC
                · simp [hax, hay]
                · exact ha D hDC⟩)
    let invF : Bool × SubC → SubInsert := fun ⟨b, ⟨τ, h1, h2⟩⟩ =>
      let σ : Equiv.Perm α := if b then Equiv.swap x y * τ else τ
      have hτx : τ x = x := h2 x fun D hD => (hdisjC D hD).1
      have hτy : τ y = y := h2 y fun D hD => (hdisjC D hD).2
      ⟨σ, fun D hD => by
        simp only [mem_insert] at hD
        rcases hD with rfl | hDC
        · simp only [σ]
          split_ifs
          · simp [smul_finset_insert, smul_finset_singleton, Equiv.Perm.mul_apply, hτx, hτy,
              pair_comm]
          · simp [smul_finset_insert, smul_finset_singleton, hτx, hτy]
        · have hD' : τ • D = D := h1 D hDC
          conv_rhs => rw [← hD']
          ext a
          simp only [mem_smul_finset]
          have hact : ∀ c ∈ D, σ c = τ c := fun c hc => by
            simp only [σ]
            split_ifs
            · rw [Equiv.Perm.mul_apply]
              have hcx : τ c ≠ x :=
                fun heq => (hdisjC D hDC).1 (hD' ▸ heq ▸ smul_mem_smul_finset hc)
              have hcy : τ c ≠ y :=
                fun heq => (hdisjC D hDC).2 (hD' ▸ heq ▸ smul_mem_smul_finset hc)
              exact Equiv.swap_apply_of_ne_of_ne hcx hcy
            · rfl
          constructor
          · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, (hact c hc).symm⟩
          · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, hact c hc⟩,
        fun a ha => by
          have hax : a ≠ x := fun heq => ha _ (mem_insert_self _ _) (by simp [heq])
          have hay : a ≠ y := fun heq => ha _ (mem_insert_self _ _) (by simp [heq])
          have hτa : τ a = a := h2 a fun D hDC => ha D (mem_insert_of_mem hDC)
          simp only [σ]
          split_ifs
          · rw [Equiv.Perm.mul_apply, hτa, Equiv.swap_apply_of_ne_of_ne hax hay]
          · exact hτa⟩
    let e : SubInsert ≃ Bool × SubC :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨σ, _, _⟩ => by
          ext a
          dsimp only [toF, invF]
          by_cases h : σ x = y
          · simp [h]
          · simp [h]
        right_inv := fun ⟨b, ⟨τ, _, h2⟩⟩ => by
          have hτx : τ x = x := h2 x fun D hD => (hdisjC D hD).1
          dsimp only [toF, invF]
          cases b
          · simp [hτx, hxy]
          · simp [hτx, Equiv.Perm.mul_apply] }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, ih h2' hd',
      card_insert_of_notMem hBC, pow_succ']

private lemma card_stabilizer_eq_two_pow_cherries {m : ℕ} (h : RankedHistory (m + 1)) :
    Fintype.card {σ : Equiv.Perm (Fin (m + 1)) // permAct σ h = h} = 2 ^ h.cherries := by
  have heq : {σ : Equiv.Perm (Fin (m + 1)) // permAct σ h = h} ≃
      {σ : Equiv.Perm (Fin (m + 1)) //
        (∀ B ∈ blocksOfCard 2 (partitionsOf h), σ • B = B) ∧
        (∀ a : Fin (m + 1), (∀ B ∈ blocksOfCard 2 (partitionsOf h), a ∉ B) → σ a = a)} :=
    Equiv.subtypeEquivRight fun σ => permAct_eq_self_iff σ h
  rw [Fintype.card_congr heq]
  convert card_perm_stabilizing_pairs (blocksOfCard 2 (partitionsOf h))
    (fun B hB => ((mem_blocksOfCard_iff h).1 hB).2) (cherries_pairwiseDisjoint h)
  rfl

/-- Orbit-stabilizer for the `S_{m+1}` action on `RankedHistory (m + 1)`: the fiber over a shape
`t` has size `(m + 1)! / 2 ^ t.cherries`. -/
private lemma card_fiber_rankedTreeShape_mul {m : ℕ} (t : RankedTreeShape (m + 1) 1) :
    letI : DecidableEq (RankedTreeShape (m + 1) 1) := Classical.decEq _
    (univ.filter (fun h : RankedHistory (m + 1) => h.rankedTreeShape = t)).card *
      2 ^ t.cherries = (m + 1).factorial := by
  classical
  obtain ⟨h0, rfl⟩ := rankedTreeShape_surjective m t
  rw [RankedHistory.cherries_rankedTreeShape, ← card_stabilizer_eq_two_pow_cherries h0]
  -- Map `σ : Perm (Fin (m + 1))` to `permAct σ h0` in the fiber; each fiber element has
  -- `|{τ | permAct τ h0 = h0}|` preimages.
  have hfiber : ∀ h ∈ univ.filter (fun h : RankedHistory (m + 1) =>
      h.rankedTreeShape = h0.rankedTreeShape),
      (univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => permAct σ h0 = h)).card =
        Fintype.card {σ : Equiv.Perm (Fin (m + 1)) // permAct σ h0 = h0} := by
    intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    obtain ⟨σ₀, hσ₀⟩ := (rankedTreeShape_eq_iff h0 h).1 hh.symm
    have hσ₀' : permAct σ₀ h0 = h := by
      apply partitionsOf_injective; rw [partitionsOf_permAct]; exact hσ₀
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ => ⟨σ₀⁻¹ * σ, by
          simp only [mem_filter, mem_univ, true_and] at hσ
          rw [permAct_mul, hσ, ← hσ₀', ← permAct_mul, inv_mul_cancel, permAct_one]⟩
        invFun := fun ⟨τ, hτ⟩ => ⟨σ₀ * τ, by
          simp only [mem_filter, mem_univ, true_and]
          rw [permAct_mul, hτ, hσ₀']⟩
        left_inv := fun ⟨σ, _⟩ => by ext a; simp
        right_inv := fun ⟨τ, _⟩ => by ext a; simp }
  have hmaps : ∀ σ : Equiv.Perm (Fin (m + 1)),
      permAct σ h0 ∈ univ.filter (fun h : RankedHistory (m + 1) =>
        h.rankedTreeShape = h0.rankedTreeShape) := by
    intro σ
    simp only [mem_filter, mem_univ, true_and]
    exact (rankedTreeShape_eq_iff _ _).2 ⟨σ⁻¹, by
      rw [partitionsOf_permAct, List.map_map]; simp [Function.comp_def]⟩
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin (m + 1)) => permAct σ h0)
    (s := (univ : Finset (Equiv.Perm (Fin (m + 1)))))
    (t := univ.filter (fun h : RankedHistory (m + 1) => h.rankedTreeShape = h0.rankedTreeShape))
    (fun σ _ => hmaps σ)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
  rw [← hsum, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### Part 4: Cherry recurrence via splitting off the most recent coalescence -/

private def pairMinMax {k : ℕ} (p : LineagePair k) : ℕ × ℕ :=
  let s : Finset ℕ := p.1.map Fin.valEmbedding
  (s.min.getD 0, s.max.getD 0)

private lemma pairMinMax_lt {k : ℕ} (p : LineagePair k) :
    (pairMinMax p).1 < (pairMinMax p).2 ∧ (pairMinMax p).2 < k := by
  obtain ⟨s, hs⟩ := p
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs
  have hmap : ({a, b} : Finset (Fin k)).map Fin.valEmbedding = {a.1, b.1} := by
    ext x; simp
  have hmin : (pairMinMax ⟨{a, b}, hs⟩).1 = min a.1 b.1 := by
    simp only [pairMinMax, hmap, min_insert, min_singleton]; rfl
  have hmax : (pairMinMax ⟨{a, b}, hs⟩).2 = max a.1 b.1 := by
    simp only [pairMinMax, hmap, max_insert, max_singleton]; rfl
  rw [hmin, hmax]
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [min_eq_left h.le, max_eq_right h.le, h, b.2]
  · simp [min_eq_right h.le, max_eq_left h.le, h, a.2]

private lemma cast_lineagePair_map {a b : ℕ} (h : a = b) (p : LineagePair a) :
    ((cast (congrArg LineagePair h) p).1.map Fin.valEmbedding) =
      p.1.map Fin.valEmbedding := by
  subst h; rfl

private def consHist (m : ℕ) (p : LineagePair (m + 2)) (t : RankedHistory (m + 1)) :
    RankedHistory (m + 2) := fun i : Fin (m + 1) =>
  if h0 : i.1 = 0 then
    cast (congrArg LineagePair (by omega)) p
  else
    cast (congrArg LineagePair (show m + 1 - (i.1 - 1) = m + 2 - i.1 by omega))
      (t ⟨i.1 - 1, by have := i.2; omega⟩)

private def consHist_equiv (m : ℕ) :
    LineagePair (m + 2) × RankedHistory (m + 1) ≃ RankedHistory (m + 2) where
  toFun q := consHist m q.1 q.2
  invFun h := (h (0 : Fin (m + 1)), fun j : Fin m =>
    cast (congrArg LineagePair (by simp [Fin.val_succ])) (h j.succ))
  left_inv q := by
    rcases q with ⟨p, t⟩
    ext1
    · simp only [consHist, Fin.val_zero, ↓reduceDIte]
      exact eq_of_heq (cast_heq _ _)
    · funext j; simp [consHist]
  right_inv h := by
    funext (i : Fin (m + 1))
    by_cases h0 : i.1 = 0
    · have hi : i = (0 : Fin (m + 1)) := Fin.ext h0
      subst hi
      simp only [consHist, Fin.val_zero, ↓reduceDIte]
      exact eq_of_heq (cast_heq _ _)
    · apply eq_of_heq
      simp only [consHist, h0, ↓reduceDIte]
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      have hi : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin m).succ = i :=
        Fin.ext (by simp; omega)
      rw [hi]

private def liftLeaf (m a b : ℕ) (B : Finset (Fin (m + 1))) : Finset (Fin (m + 2)) :=
  univ.filter fun i =>
    if hlt : i.1 < b then
      if hlt' : i.1 < m + 1 then ⟨i.1, hlt'⟩ ∈ B else False
    else if i.1 = b then
      ∃ j ∈ B, j.1 = a
    else
      ⟨i.1 - 1, by have := i.2; omega⟩ ∈ B

private lemma liftLeaf_injective {m a b : ℕ} (_hab : a < b) (_hb : b < m + 2) :
    Function.Injective (liftLeaf m a b) := by
  intro B₁ B₂ heq
  ext j
  have hj1 : j.1 < m + 1 := j.2
  by_cases hjb : j.1 < b
  · have hmem := congrArg (fun S => (⟨j.1, by omega⟩ : Fin (m + 2)) ∈ S) heq
    simp only [liftLeaf, mem_filter, mem_univ, true_and, hjb, hj1, ↓reduceDIte] at hmem
    exact eq_iff_iff.1 hmem
  · have hmem := congrArg (fun S => (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) ∈ S) heq
    have h1 : ¬ j.1 + 1 < b := by omega
    have h2 : j.1 + 1 ≠ b := by omega
    simpa [liftLeaf, h1, h2] using hmem

private lemma card_liftLeaf {m a b : ℕ} (hab : a < b) (hb : b < m + 2)
    (B : Finset (Fin (m + 1))) :
    (liftLeaf m a b B).card = B.card + if (⟨a, by omega⟩ : Fin (m + 1)) ∈ B then 1 else 0 := by
  let e : Fin (m + 1) → Fin (m + 2) := fun j =>
    if h : j.1 < b then ⟨j.1, by have := j.2; omega⟩ else ⟨j.1 + 1, by have := j.2; omega⟩
  have he_inj : Function.Injective e := by
    intro j₁ j₂ h
    ext
    dsimp only [e] at h
    split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega
  have hsplit : liftLeaf m a b B = B.image e ∪
      (if (⟨a, by omega⟩ : Fin (m + 1)) ∈ B then {(⟨b, hb⟩ : Fin (m + 2))} else ∅) := by
    ext i
    have hi2 := i.2
    simp only [liftLeaf, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · intro hi
      by_cases h1 : i.1 < b
      · have h1' : i.1 < m + 1 := by omega
        simp only [h1, h1', ↓reduceDIte] at hi
        exact Or.inl ⟨⟨i.1, h1'⟩, hi, by simp [e, h1]⟩
      · by_cases h2 : i.1 = b
        · have h1' : ¬ b < b := lt_irrefl b
          simp only [h2, h1', ↓reduceDIte, ↓reduceIte] at hi
          right
          obtain ⟨j, hj, hja⟩ := hi
          have haB : (⟨a, by omega⟩ : Fin (m + 1)) ∈ B := by
            convert hj using 1; exact Fin.ext hja.symm
          simp [haB, Fin.ext_iff, h2]
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hi
          exact Or.inl ⟨⟨i.1 - 1, by omega⟩, hi, by
            have : ¬ i.1 - 1 < b := by omega
            simp [e, this, Fin.ext_iff]; omega⟩
    · rintro (⟨j, hj, rfl⟩ | hi)
      · have hj2 := j.2
        by_cases h1 : j.1 < b
        · simp only [e, h1, hj2, ↓reduceDIte]
          exact hj
        · have hnb : ¬ j.1 + 1 < b := by omega
          have hneb : j.1 + 1 ≠ b := by omega
          simp only [e, h1, hnb, hneb, ↓reduceDIte, ↓reduceIte]
          convert hj using 1
          exact Fin.ext (by simp)
      · split_ifs at hi with haB
        · rw [mem_singleton] at hi; subst hi
          have h1 : ¬ b < b := lt_irrefl b
          simp only [h1, ↓reduceDIte, ↓reduceIte]
          exact ⟨⟨a, by omega⟩, haB, rfl⟩
        · simp at hi
  rw [hsplit, card_union_of_disjoint, card_image_of_injective _ he_inj]
  · split_ifs <;> simp
  · rw [disjoint_left]
    intro i hi1 hi2
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi1
    split_ifs at hi2 with haB
    · rw [mem_singleton, Fin.ext_iff] at hi2
      dsimp only [e] at hi2
      split_ifs at hi2 <;> simp at hi2 <;> omega
    · simp at hi2

private lemma mergeBlocks_map_liftLeaf {m a b : ℕ} (_hab : a < b) (_hb : b < m + 2)
    (bs : List (Finset (Fin (m + 1)))) (u v : ℕ) :
    mergeBlocks (bs.map (liftLeaf m a b)) u v =
      (mergeBlocks bs u v).map (liftLeaf m a b) := by
  have hunion : ∀ B C : Finset (Fin (m + 1)),
      liftLeaf m a b (B ∪ C) = liftLeaf m a b B ∪ liftLeaf m a b C := by
    intro B C
    ext i
    simp only [liftLeaf, mem_filter, mem_univ, true_and, mem_union]
    split_ifs <;> simp [or_and_right, exists_or]
  have hemp : liftLeaf m a b ∅ = ∅ := by
    ext i; simp only [liftLeaf, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    split_ifs <;> simp
  have hgetD : ∀ k : ℕ, (bs.map (liftLeaf m a b)).getD k ∅ =
      liftLeaf m a b (bs.getD k ∅) := by
    intro k
    by_cases hk : k < bs.length
    · rw [List.getD_eq_getElem _ ∅ (by simp [hk]), List.getElem_map,
        List.getD_eq_getElem _ ∅ hk]
    · rw [List.getD_eq_default _ ∅ (by simp; omega), List.getD_eq_default _ ∅ (by omega), hemp]
  unfold mergeBlocks
  rw [hgetD u, hgetD v, ← hunion, ← List.map_set, ← List.eraseIdx_map]

private lemma blocksAfter_consHist_succ (m : ℕ) (p : LineagePair (m + 2))
    (t : RankedHistory (m + 1)) (k : ℕ) (hk : k ≤ m) :
    blocksAfter (consHist m p t) (k + 1) =
      (blocksAfter t k).map (liftLeaf m (pairMinMax p).1 (pairMinMax p).2) := by
  obtain ⟨hab, hb⟩ := pairMinMax_lt p
  set a := (pairMinMax p).1
  set b := (pairMinMax p).2
  induction k with
  | zero =>
    have hstep : blocksAfter (consHist m p t) 1 =
        mergeBlocks ((List.finRange (m + 2)).map fun j => ({j} : Finset (Fin (m + 2)))) a b := by
      unfold blocksAfter
      have h0 : (List.finRange (m + 2 - 1)).take 1 = [⟨0, by omega⟩] := by
        apply List.ext_getElem <;> simp
      rw [h0, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hstep]
    have hzero : blocksAfter t 0 =
        (List.finRange (m + 1)).map fun j => ({j} : Finset (Fin (m + 1))) := by
      simp [blocksAfter]
    rw [hzero, List.map_map]
    let L0 : List (Finset (Fin (m + 2))) := (List.finRange (m + 2)).map fun j => {j}
    have hmb : mergeBlocks L0 a b = (L0.set a ({⟨a, by omega⟩} ∪ {⟨b, hb⟩})).eraseIdx b := by
      unfold mergeBlocks
      rw [List.getD_eq_getElem L0 ∅ (by simp [L0]; omega),
        List.getD_eq_getElem L0 ∅ (by simp [L0, hb])]
      simp [L0]
    change mergeBlocks L0 a b = _
    rw [hmb]
    apply List.ext_getElem
    · rw [List.length_eraseIdx_of_lt (by simp [L0, hb]), List.length_set]
      simp [L0]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi2
      rw [List.getElem_eraseIdx]
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
      split_ifs with h1
      · by_cases hia : i = a
        · subst hia
          rw [List.getElem_set_self]
          ext x
          have hx2 := x.2
          simp only [liftLeaf, mem_filter, mem_univ, true_and, mem_union, mem_singleton]
          split_ifs with hx1 hx1' hx2'
          · simp [Fin.ext_iff]; omega
          · omega
          · simp [Fin.ext_iff, hx2']
          · simp [Fin.ext_iff]; omega
        · rw [List.getElem_set_ne (Ne.symm hia)]
          ext x
          have hx2 := x.2
          simp only [L0, List.getElem_map, List.getElem_finRange, liftLeaf, mem_filter, mem_univ,
            true_and, mem_singleton]
          split_ifs with hx1 hx1' hx2'
          · simp [Fin.ext_iff]
          · omega
          · simp [Fin.ext_iff, hia, hx2', eq_comm]; omega
          · simp [Fin.ext_iff]; omega
      · rw [List.getElem_set_ne (by omega)]
        ext x
        have hx2 := x.2
        simp only [L0, List.getElem_map, List.getElem_finRange, liftLeaf, mem_filter, mem_univ,
          true_and, mem_singleton]
        split_ifs with hx1 hx1' hx2'
        · simp [Fin.ext_iff]; omega
        · omega
        · simp [Fin.ext_iff, hx2']; omega
        · simp [Fin.ext_iff]; omega
  | succ k ih =>
    have h1 : (List.finRange (m + 2 - 1)).take (k + 2) =
        (List.finRange (m + 2 - 1)).take (k + 1) ++ [⟨k + 1, by omega⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have h2 : (List.finRange (m + 1 - 1)).take (k + 1) =
        (List.finRange (m + 1 - 1)).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have hstep1 : blocksAfter (consHist m p t) (k + 2) =
        mergeBlocks (blocksAfter (consHist m p t) (k + 1))
          (((consHist m p t ⟨k + 1, by omega⟩).1.map Fin.valEmbedding).min.getD 0)
          (((consHist m p t ⟨k + 1, by omega⟩).1.map Fin.valEmbedding).max.getD 0) := by
      unfold blocksAfter
      rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep2 : blocksAfter t (k + 1) =
        mergeBlocks (blocksAfter t k)
          (((t ⟨k, by omega⟩).1.map Fin.valEmbedding).min.getD 0)
          (((t ⟨k, by omega⟩).1.map Fin.valEmbedding).max.getD 0) := by
      unfold blocksAfter
      rw [h2, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep1, ih (by omega), mergeBlocks_map_liftLeaf hab hb, hstep2]
    have hmap_eq : (consHist m p t ⟨k + 1, by omega⟩).1.map Fin.valEmbedding =
        (t ⟨k, by omega⟩).1.map Fin.valEmbedding := by
      simp only [consHist, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      exact cast_lineagePair_map (show m + 1 - k = m + 2 - (k + 1) by omega) _
    rw [hmap_eq]

/-- Exact cherry count of `consHist m p t`: if the merged leaf `a = (pairMinMax p).1` belongs to
an existing cherry of `t`, the cherry count stays `t.cherries`; otherwise it increases by `1`. -/
private lemma cherries_consHist (m : ℕ) (p : LineagePair (m + 2)) (t : RankedHistory (m + 1)) :
    (consHist m p t).cherries =
      if ∃ B ∈ blocksOfCard 2 (partitionsOf t),
          (⟨(pairMinMax p).1, by have := pairMinMax_lt p; omega⟩ : Fin (m + 1)) ∈ B
      then t.cherries else t.cherries + 1 := by
  obtain ⟨hab, hb⟩ := pairMinMax_lt p
  set a := (pairMinMax p).1
  set b := (pairMinMax p).2
  set aFin : Fin (m + 1) := ⟨a, by omega⟩
  have hpart : partitionsOf (consHist m p t) =
      ((univ : Finset (Fin (m + 2))).image ({·})) ::
        (partitionsOf t).map (Finset.image (liftLeaf m a b)) := by
    apply List.ext_getElem
    · simp [length_partitionsOf]
    · intro k hk1 hk2
      rw [length_partitionsOf] at hk1
      rw [← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; exact hk1)]
      rcases k with _ | k
      · exact partitionsOf_getD_zero (consHist m p t)
      · simp only [List.getElem_cons_succ, List.getElem_map]
        have h1 : (partitionsOf (consHist m p t)).getD (k + 1) ∅ =
            (blocksAfter (consHist m p t) (k + 1)).toFinset := by
          simp [partitionsOf, blocksOf, hk1]
        have h2 : (partitionsOf t)[k]'(by rw [length_partitionsOf]; omega) =
            (blocksAfter t k).toFinset := by
          rw [← List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega)]
          simp [partitionsOf, blocksOf, show k < m + 1 by omega]
        rw [h1, h2, blocksAfter_consHist_succ m p t k (by omega)]
        ext B; simp; rfl
  have hcherries_eq : blocksOfCard 2 (partitionsOf (consHist m p t)) =
      ((partitionsOf t).toFinset.biUnion id |>.filter
        fun B => B.card + (if aFin ∈ B then 1 else 0) = 2).image (liftLeaf m a b) := by
    rw [hpart]
    ext C
    simp only [blocksOfCard, mem_filter, mem_biUnion, List.mem_toFinset, List.mem_cons,
      List.mem_map, id_eq, mem_image]
    constructor
    · rintro ⟨⟨S, rfl | ⟨S', hS', rfl⟩, hCS⟩, hCc⟩
      · obtain ⟨x, -, rfl⟩ := mem_image.1 hCS
        simp at hCc
      · obtain ⟨B, hBS', rfl⟩ := mem_image.1 hCS
        refine ⟨B, ⟨⟨S', hS', hBS'⟩, ?_⟩, rfl⟩
        rw [← card_liftLeaf hab hb B]; exact hCc
    · rintro ⟨B, ⟨⟨S', hS', hBS'⟩, hBc⟩, rfl⟩
      refine ⟨⟨S'.image (liftLeaf m a b), Or.inr ⟨S', hS', rfl⟩, mem_image_of_mem _ hBS'⟩, ?_⟩
      rw [card_liftLeaf hab hb B]; exact hBc
  rw [RankedHistory.cherries, historyBlockCount, hcherries_eq,
    card_image_of_injective _ (liftLeaf_injective hab hb)]
  -- Split the filtered set into `{aFin}` and `blocksOfCard 2 (partitionsOf t)` minus any cherry
  -- containing `aFin`
  have ha_mem_union : ({aFin} : Finset (Fin (m + 1))) ∈ (partitionsOf t).toFinset.biUnion id := by
    rw [mem_biUnion]
    refine ⟨(partitionsOf t).getD 0 ∅, ?_, ?_⟩
    · rw [List.mem_toFinset, List.getD_eq_getElem _ ∅ (by rw [length_partitionsOf]; omega)]
      exact List.getElem_mem _
    · rw [partitionsOf_getD_zero]; exact mem_image_of_mem _ (mem_univ aFin)
  have hfilt_eq : ((partitionsOf t).toFinset.biUnion id |>.filter
      fun B => B.card + (if aFin ∈ B then 1 else 0) = 2) =
      insert {aFin} ((blocksOfCard 2 (partitionsOf t)).filter fun B => aFin ∉ B) := by
    ext B
    simp only [mem_filter, mem_insert, blocksOfCard]
    constructor
    · rintro ⟨hBU, hBc⟩
      by_cases haB : aFin ∈ B
      · left
        simp only [haB, ↓reduceIte] at hBc
        have hB1 : B.card = 1 := by omega
        obtain ⟨x, rfl⟩ := card_eq_one.1 hB1
        rw [mem_singleton] at haB; subst haB; rfl
      · right
        simp only [haB, ↓reduceIte] at hBc
        exact ⟨⟨hBU, by omega⟩, haB⟩
    · rintro (rfl | ⟨⟨hBU, hB2⟩, haB⟩)
      · exact ⟨ha_mem_union, by simp⟩
      · exact ⟨hBU, by simp [haB, hB2]⟩
  rw [hfilt_eq, card_insert_of_notMem (by simp [blocksOfCard])]
  split_ifs with hex
  · obtain ⟨B₀, hB₀, haB₀⟩ := hex
    have hsub : (blocksOfCard 2 (partitionsOf t)).filter (fun B => aFin ∉ B) =
        (blocksOfCard 2 (partitionsOf t)).erase B₀ := by
      ext B
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hB, haB⟩
        exact ⟨fun h => haB (h ▸ haB₀), hB⟩
      · rintro ⟨hBB₀, hB⟩
        refine ⟨hB, fun haB => ?_⟩
        exact disjoint_left.1 (cherries_pairwiseDisjoint t hB hB₀ hBB₀) haB haB₀
    rw [hsub, card_erase_of_mem hB₀]
    have hpos : 1 ≤ (blocksOfCard 2 (partitionsOf t)).card := card_pos.2 ⟨B₀, hB₀⟩
    change (blocksOfCard 2 (partitionsOf t)).card - 1 + 1 = (blocksOfCard 2 (partitionsOf t)).card
    omega
  · push Not at hex
    have hsub : (blocksOfCard 2 (partitionsOf t)).filter (fun B => aFin ∉ B) =
        blocksOfCard 2 (partitionsOf t) :=
      filter_true_of_mem fun B hB => hex B hB
    rw [hsub]
    rfl

private lemma pgf_two : pgf 2 = Polynomial.X := by
  have hcard : Fintype.card (RankedHistory 2) = 1 := by
    rw [card_rankedHistory]; decide
  have hall : ∀ h : RankedHistory 2, h.cherries = 1 := by
    intro h
    have h1 : ({univ} : Finset (Finset (Fin 2))) = (partitionsOf h).getD 1 ∅ :=
      (partitionsOf_getD_pred h (by omega)).symm
    have hmem : (univ : Finset (Fin 2)) ∈ blocksOfCard 2 (partitionsOf h) :=
      (mem_blocksOfCard_iff h).2 ⟨⟨1, by omega, h1 ▸ mem_singleton_self _⟩, by simp⟩
    have hpos : 1 ≤ h.cherries := card_pos.2 ⟨univ, hmem⟩
    have hle : h.cherries ≤ 1 := cherries_le_pred h
    omega
  simp only [pgf, hcard, Nat.cast_one, div_one]
  have hsum : (∑ h : RankedHistory 2, Polynomial.monomial h.cherries (1 : ℚ)) =
      ∑ _h : RankedHistory 2, Polynomial.X :=
    sum_congr rfl fun h _ => by rw [hall h, Polynomial.monomial_one_one_eq_X]
  rw [hsum, sum_const, card_univ, hcard, one_smul]

private lemma pgf_three : pgf 3 = Polynomial.X := by
  have hall : ∀ h : RankedHistory 3, h.cherries = 1 := by
    intro h
    have h1 : 1 ≤ h.cherries := by
      -- At step 0, two singletons merge into a 2-leaf block at rank 1
      obtain ⟨X, hX, Y, hY, hXY, hS'⟩ := partitionsOf_getD_succ h (t := 0) (by omega)
      rw [partitionsOf_getD_zero] at hX hY
      obtain ⟨x, -, rfl⟩ := mem_image.1 hX
      obtain ⟨y, -, rfl⟩ := mem_image.1 hY
      have hxy : x ≠ y := fun heq => hXY (by subst heq; rfl)
      have hmem : ({x} ∪ {y} : Finset (Fin 3)) ∈ blocksOfCard 2 (partitionsOf h) :=
        (mem_blocksOfCard_iff h).2 ⟨⟨1, by omega, hS' ▸ mem_insert_self _ _⟩, by
          rw [card_union_of_disjoint (disjoint_singleton.2 hxy), card_singleton, card_singleton]⟩
      exact card_pos.2 ⟨_, hmem⟩
    have h2 : 2 * h.cherries ≤ 3 := two_mul_cherries_le h
    omega
  have hc : (Fintype.card (RankedHistory 3) : ℚ) ≠ 0 := by
    have : Fintype.card (RankedHistory 3) = 3 := by rw [card_rankedHistory]; decide
    rw [this]; norm_num
  simp only [pgf]
  have hsum : (∑ h : RankedHistory 3,
      Polynomial.monomial h.cherries (1 / (Fintype.card (RankedHistory 3) : ℚ))) =
      ∑ _h : RankedHistory 3,
        Polynomial.C (1 / (Fintype.card (RankedHistory 3) : ℚ)) * Polynomial.X :=
    sum_congr rfl fun h _ => by
      rw [hall h, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  rw [hsum, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← Polynomial.C_eq_natCast,
    ← Polynomial.C_mul, mul_one_div_cancel hc, map_one, one_mul]

/-- Fundamental recurrence for the cherry probability generating polynomial: for `n ≥ 2`,
`G_{n+1}(X) = X * G_n(X) + (2 / n) * X * (1 - X) * G_n'(X)`. -/
private lemma pgf_succ (n : ℕ) (hn : 2 ≤ n) :
    pgf (n + 1) = Polynomial.X * pgf n +
      Polynomial.C (2 / (n : ℚ)) * Polynomial.X * (1 - Polynomial.X) * (pgf n).derivative := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  -- Define `hasCherry t a` for `t : RankedHistory (m + 1)` and `a : Fin (m + 1)`
  let hasCh (t : RankedHistory (m + 1)) (a : Fin (m + 1)) : Prop :=
    ∃ B ∈ blocksOfCard 2 (partitionsOf t), a ∈ B
  -- Symmetry under `permAct`: `∑ t, X ^ (if hasCh t a then t.cherries else t.cherries + 1)`
  -- is independent of `a : Fin (m + 1)`!
  let S (a : Fin (m + 1)) : Polynomial ℚ :=
    ∑ t : RankedHistory (m + 1),
      if hasCh t a then Polynomial.X ^ t.cherries else Polynomial.X ^ (t.cherries + 1)
  have hS_const : ∀ a b : Fin (m + 1), S a = S b := by
    intro a b
    dsimp only [S]
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a b
    refine Fintype.sum_equiv (Equiv.ofBijective (permAct σ) (permAct_bijective σ)) _ _ fun t => ?_
    simp only [Equiv.ofBijective_apply, cherries_permAct]
    have hiff : hasCh t a ↔ hasCh (permAct σ t) b := by
      simp only [hasCh, partitionsOf_permAct, blocksOfCard_relabel]
      constructor
      · rintro ⟨B, hB, haB⟩
        exact ⟨σ • B, smul_mem_smul_finset hB, by
          simpa [σ] using smul_mem_smul_finset (a := σ) haB⟩
      · rintro ⟨C, hC, hbC⟩
        obtain ⟨B, hB, rfl⟩ := mem_smul_finset.1 hC
        obtain ⟨x, hxB, hxb⟩ := mem_smul_finset.1 hbC
        have hxa : x = a := by
          have : σ x = σ a := by simpa [σ] using hxb
          exact σ.injective this
        exact ⟨B, hB, hxa ▸ hxB⟩
    simp only [hiff]
  -- Sum over `p : LineagePair (m + 2)` and `t : RankedHistory (m + 1)`
  have hsum_cons : (∑ h : RankedHistory (m + 2), Polynomial.X ^ h.cherries) =
      ((m + 2).choose 2 : ℚ) • S ⟨0, Nat.zero_lt_succ m⟩ := by
    rw [← Fintype.sum_equiv (consHist_equiv m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ p : LineagePair (m + 2),
        (∑ t : RankedHistory (m + 1), Polynomial.X ^ (consHist m p t).cherries) =
          S ⟨0, Nat.zero_lt_succ m⟩ := by
      intro p
      have h1 : (∑ t : RankedHistory (m + 1), Polynomial.X ^ (consHist m p t).cherries) =
          S ⟨(pairMinMax p).1, by have := pairMinMax_lt p; omega⟩ := by
        refine sum_congr rfl fun t _ => ?_
        rw [cherries_consHist]
        split_ifs <;> rfl
      rw [h1, hS_const _ ⟨0, Nat.zero_lt_succ m⟩]
    dsimp only [consHist_equiv, Equiv.coe_fn_mk]
    rw [sum_congr rfl fun p _ => hterm p, sum_const, card_univ, card_lineagePair]
    rw [nsmul_eq_mul, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
  -- On the other hand, `(m + 1) • S 0 = ∑ a, S a`
  have hsum_all : ((m + 1 : ℕ) : ℚ) • S ⟨0, Nat.zero_lt_succ m⟩ =
      ∑ t : RankedHistory (m + 1),
        (Polynomial.C ((2 * t.cherries : ℕ) : ℚ) * Polynomial.X ^ t.cherries +
         Polynomial.C (((m + 1) - 2 * t.cherries : ℕ) : ℚ) * Polynomial.X ^ (t.cherries + 1)) := by
    have h1 : ((m + 1 : ℕ) : ℚ) • S ⟨0, Nat.zero_lt_succ m⟩ = ∑ a : Fin (m + 1), S a := by
      have : (∑ a : Fin (m + 1), S a) = ∑ _a : Fin (m + 1), S ⟨0, Nat.zero_lt_succ m⟩ :=
        sum_congr rfl fun a _ => hS_const a _
      rw [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Polynomial.smul_eq_C_mul]
      simp
    rw [h1]
    dsimp only [S]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have hcard_ch : (univ.filter fun a : Fin (m + 1) => hasCh t a).card = 2 * t.cherries := by
      have heq : univ.filter (fun a : Fin (m + 1) => hasCh t a) =
          (blocksOfCard 2 (partitionsOf t)).biUnion id := by
        ext a; simp [hasCh]
      rw [heq, card_biUnion (cherries_pairwiseDisjoint t)]
      simp only [id_eq]
      have hsum : ∑ B ∈ blocksOfCard 2 (partitionsOf t), B.card =
          ∑ _B ∈ blocksOfCard 2 (partitionsOf t), 2 :=
        sum_congr rfl fun B hB => ((mem_blocksOfCard_iff t).1 hB).2
      rw [hsum, sum_const, smul_eq_mul, mul_comm]; rfl
    have hcard_noch : (univ.filter fun a : Fin (m + 1) => ¬ hasCh t a).card =
        (m + 1) - 2 * t.cherries := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m + 1))))
        (p := fun a => hasCh t a)
      rw [hcard_ch, card_univ, Fintype.card_fin] at this
      omega
    rw [sum_ite, sum_const, sum_const, hcard_ch, hcard_noch, nsmul_eq_mul, nsmul_eq_mul,
      Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
  -- Express `pgf k` as `(1 / |H_k|) * ∑ h, X ^ h.cherries`
  have hpgf_eq : ∀ k : ℕ, pgf k =
      Polynomial.C (1 / (Fintype.card (RankedHistory k) : ℚ)) *
        ∑ h : RankedHistory k, Polynomial.X ^ h.cherries := by
    intro k
    simp only [pgf, Finset.mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hpgf_deriv : (pgf (m + 1)).derivative =
      Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) *
        ∑ t : RankedHistory (m + 1),
          Polynomial.C (t.cherries : ℚ) * Polynomial.X ^ (t.cherries - 1) := by
    rw [hpgf_eq, Polynomial.derivative_C_mul, map_sum]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
  have hcard_step : Fintype.card (RankedHistory (m + 2)) =
      (m + 2).choose 2 * Fintype.card (RankedHistory (m + 1)) := by
    rw [← Fintype.card_congr (consHist_equiv m), Fintype.card_prod, card_lineagePair]
  have hchoose_pos : ((m + 2).choose 2 : ℚ) ≠ 0 := by
    have : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  have hcard_pos : (Fintype.card (RankedHistory (m + 1)) : ℚ) ≠ 0 := by
    have h0 : Fintype.card (RankedHistory (m + 1)) ≠ 0 := by
      intro hz
      have h := card_rankedHistory_mul_two_pow (m + 1)
      have hpos : 0 < (m + 1).factorial * m.factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      rw [hz, zero_mul] at h
      exact hpos.ne' h.symm
    exact_mod_cast h0
  have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  -- Combine `hsum_cons` and `hsum_all`
  have hstep_poly : pgf (m + 2) =
      Polynomial.C (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
        ∑ t : RankedHistory (m + 1),
          (Polynomial.C ((2 * t.cherries : ℕ) : ℚ) * Polynomial.X ^ t.cherries +
           Polynomial.C (((m + 1) - 2 * t.cherries : ℕ) : ℚ) *
             Polynomial.X ^ (t.cherries + 1)) := by
    rw [hpgf_eq (m + 2), hsum_cons, hcard_step, Nat.cast_mul, Polynomial.smul_eq_C_mul,
      ← mul_assoc, ← Polynomial.C_mul]
    have hcoeff : (1 / (((m + 2).choose 2 : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
        ((m + 2).choose 2 : ℚ) =
        (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) * ((m + 1 : ℕ) : ℚ) := by
      field_simp [hchoose_pos, hcard_pos, hm_ne]
    rw [hcoeff, Polynomial.C_mul, mul_assoc]
    have hsmul : Polynomial.C ((m + 1 : ℕ) : ℚ) * S ⟨0, Nat.zero_lt_succ m⟩ =
        ((m + 1 : ℕ) : ℚ) • S ⟨0, Nat.zero_lt_succ m⟩ := (Polynomial.smul_eq_C_mul _).symm
    rw [hsmul, hsum_all]
  rw [hstep_poly, hpgf_deriv, hpgf_eq (m + 1)]
  -- Distribute and match term-by-term inside `∑ t`
  have hrhs : Polynomial.X *
        (Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) *
          ∑ t : RankedHistory (m + 1), Polynomial.X ^ t.cherries) +
      Polynomial.C (2 / ((m + 1 : ℕ) : ℚ)) * Polynomial.X * (1 - Polynomial.X) *
        (Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) *
          ∑ t : RankedHistory (m + 1),
            Polynomial.C (t.cherries : ℚ) * Polynomial.X ^ (t.cherries - 1)) =
      Polynomial.C (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
        ∑ t : RankedHistory (m + 1),
          (Polynomial.C ((2 * t.cherries : ℕ) : ℚ) * Polynomial.X ^ t.cherries +
           Polynomial.C (((m + 1) - 2 * t.cherries : ℕ) : ℚ) *
             Polynomial.X ^ (t.cherries + 1)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have h2le : 2 * t.cherries ≤ m + 1 := two_mul_cherries_le t
    have hsub_cast : (((m + 1) - 2 * t.cherries : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) - 2 * (t.cherries : ℚ) := by
      rw [Nat.cast_sub h2le]; push_cast; ring
    rw [hsub_cast]
    by_cases hct : t.cherries = 0
    · rw [hct]
      simp only [Nat.cast_zero, map_zero, zero_mul, zero_add, mul_zero, sub_zero,
        pow_zero, pow_one, mul_one, add_zero]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_comm Polynomial.X]
      congr 1
      have : (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
          ((m + 1 : ℕ) : ℚ) = 1 / (Fintype.card (RankedHistory (m + 1)) : ℚ) := by
        field_simp [hm_ne, hcard_pos]
      rw [this]
    · have hxpow : Polynomial.X * (Polynomial.X : Polynomial ℚ) ^ (t.cherries - 1) =
          Polynomial.X ^ t.cherries := by
        rw [← pow_succ', show t.cherries - 1 + 1 = t.cherries by omega]
      have hxpow1 : (Polynomial.X : Polynomial ℚ) ^ (t.cherries + 1) =
          Polynomial.X * Polynomial.X ^ t.cherries := pow_succ' _ _
      rw [hxpow1]
      have hC1 : Polynomial.C (2 / ((m + 1 : ℕ) : ℚ)) *
          Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) =
          Polynomial.C (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
            Polynomial.C 2 := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul]; congr 1; field_simp [hm_ne, hcard_pos]
      have hC2 : Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) =
          Polynomial.C (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
            Polynomial.C ((m + 1 : ℕ) : ℚ) := by
        rw [← Polynomial.C_mul]; congr 1; field_simp [hm_ne, hcard_pos]
      have hC3 : Polynomial.C ((2 * t.cherries : ℕ) : ℚ) =
          Polynomial.C 2 * Polynomial.C (t.cherries : ℚ) := by
        rw [← Polynomial.C_mul]; push_cast; rfl
      have hC4 : Polynomial.C (((m + 1 : ℕ) : ℚ) - 2 * (t.cherries : ℚ)) =
          Polynomial.C ((m + 1 : ℕ) : ℚ) - Polynomial.C 2 * Polynomial.C (t.cherries : ℚ) := by
        rw [map_sub, map_mul, map_ofNat]
      calc Polynomial.X *
              (Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) *
                Polynomial.X ^ t.cherries) +
            Polynomial.C (2 / ((m + 1 : ℕ) : ℚ)) * Polynomial.X * (1 - Polynomial.X) *
              (Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) *
                (Polynomial.C (t.cherries : ℚ) * Polynomial.X ^ (t.cherries - 1)))
          = Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ)) *
              (Polynomial.X * Polynomial.X ^ t.cherries) +
            (Polynomial.C (2 / ((m + 1 : ℕ) : ℚ)) *
              Polynomial.C (1 / (Fintype.card (RankedHistory (m + 1)) : ℚ))) *
              Polynomial.C (t.cherries : ℚ) * (1 - Polynomial.X) *
              (Polynomial.X * Polynomial.X ^ (t.cherries - 1)) := by ring
        _ = Polynomial.C (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
              (Polynomial.C ((m + 1 : ℕ) : ℚ) * (Polynomial.X * Polynomial.X ^ t.cherries) +
               Polynomial.C 2 * Polynomial.C (t.cherries : ℚ) * (1 - Polynomial.X) *
                Polynomial.X ^ t.cherries) := by rw [hC1, hC2, hxpow]; ring
        _ = Polynomial.C (1 / (((m + 1 : ℕ) : ℚ) * Fintype.card (RankedHistory (m + 1)))) *
              (Polynomial.C ((2 * t.cherries : ℕ) : ℚ) * Polynomial.X ^ t.cherries +
               Polynomial.C (((m + 1 : ℕ) : ℚ) - 2 * (t.cherries : ℚ)) *
                (Polynomial.X * Polynomial.X ^ t.cherries)) := by rw [hC3, hC4]; ring
  exact hrhs.symm

/-! ### Part 5: First and second factorial moments from `pgf_succ` -/

private lemma pgf_deriv_eval_one (n : ℕ) :
    (pgf n).derivative.eval 1 =
      (∑ h : RankedHistory n, (h.cherries : ℚ)) / Fintype.card (RankedHistory n) := by
  simp only [pgf, map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_monomial,
    Polynomial.eval_monomial, one_pow, mul_one, Finset.sum_div]
  refine sum_congr rfl fun h _ => by ring

private lemma pgf_deriv2_eval_one (n : ℕ) :
    (pgf n).derivative.derivative.eval 1 =
      (∑ h : RankedHistory n, (h.cherries : ℚ) * ((h.cherries : ℚ) - 1)) /
        Fintype.card (RankedHistory n) := by
  simp only [pgf, map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_monomial,
    Polynomial.eval_monomial, one_pow, mul_one, Finset.sum_div]
  refine sum_congr rfl fun h _ => ?_
  by_cases hc : h.cherries = 0
  · simp [hc]
  · rw [Nat.cast_sub (show 1 ≤ h.cherries by omega), Nat.cast_one]
    ring

private lemma pgf_deriv_succ_eval_one (n : ℕ) (hn : 2 ≤ n) :
    (pgf (n + 1)).derivative.eval 1 =
      1 + ((n : ℚ) - 2) / (n : ℚ) * (pgf n).derivative.eval 1 := by
  have h := congrArg (fun p => p.derivative.eval 1) (pgf_succ n hn)
  simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, pgf_eval_one] at h
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [h]
  field_simp [hn0]
  ring

private lemma pgf_deriv2_succ_eval_one (n : ℕ) (hn : 2 ≤ n) :
    (pgf (n + 1)).derivative.derivative.eval 1 =
      2 * ((n : ℚ) - 2) / (n : ℚ) * (pgf n).derivative.eval 1 +
      ((n : ℚ) - 4) / (n : ℚ) * (pgf n).derivative.derivative.eval 1 := by
  have h := congrArg (fun p => p.derivative.derivative.eval 1) (pgf_succ n hn)
  simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    zero_mul, mul_zero, zero_add, add_zero, sub_self, one_mul, mul_one] at h
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [h]
  field_simp [hn0]
  ring

private lemma pgf_deriv_eval_one_eq (n : ℕ) (hn : 2 < n) :
    (pgf n).derivative.eval 1 = (n : ℚ) / 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero =>
    rw [zero_add, pgf_three, Polynomial.derivative_X, Polynomial.eval_one]
    norm_num
  | succ k ih =>
    have hk : 2 ≤ k + 3 := by omega
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pgf_deriv_succ_eval_one (k + 3) hk, ih (by omega)]
    have hne : ((k + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

private lemma pgf_deriv2_eval_one_eq (n : ℕ) (hn : 5 ≤ n) :
    (pgf n).derivative.derivative.eval 1 =
      (n : ℚ) ^ 2 / 9 - 13 * (n : ℚ) / 45 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  induction k with
  | zero =>
    -- Compute from `n = 3 -> 4 -> 5`
    have h3 : (pgf 3).derivative.derivative.eval 1 = 0 := by
      rw [pgf_three, Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_zero]
    have h4 : (pgf 4).derivative.derivative.eval 1 = 2 / 3 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pgf_deriv2_succ_eval_one 3 (by omega),
        pgf_deriv_eval_one_eq 3 (by omega), h3]
      norm_num
    have h5 : (pgf 5).derivative.derivative.eval 1 = 4 / 3 := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pgf_deriv2_succ_eval_one 4 (by omega),
        pgf_deriv_eval_one_eq 4 (by omega), h4]
      norm_num
    rw [zero_add, h5]
    norm_num
  | succ k ih =>
    have hk : 2 ≤ k + 5 := by omega
    rw [show k + 1 + 5 = (k + 5) + 1 by omega, pgf_deriv2_succ_eval_one (k + 5) hk,
      pgf_deriv_eval_one_eq (k + 5) (by omega), ih (by omega)]
    have hne : ((k + 5 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring

/-! ### Part 6: PDE operator on `(Polynomial ℚ)⟦z⟧` for `weightedSeries_closedForm` -/

private noncomputable def dU (f : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).derivative

private lemma coeff_dU (f : PowerSeries (Polynomial ℚ)) (n : ℕ) :
    PowerSeries.coeff n (dU f) = (PowerSeries.coeff n f).derivative :=
  PowerSeries.coeff_mk n _

private lemma dU_add (f g : PowerSeries (Polynomial ℚ)) : dU (f + g) = dU f + dU g := by
  exact PowerSeries.ext fun n => by simp [coeff_dU]

private lemma dU_sub (f g : PowerSeries (Polynomial ℚ)) : dU (f - g) = dU f - dU g := by
  exact PowerSeries.ext fun n => by simp [coeff_dU]

private lemma dU_mul (f g : PowerSeries (Polynomial ℚ)) :
    dU (f * g) = f * dU g + dU f * g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_dU, PowerSeries.coeff_mul, map_add, map_sum, Polynomial.derivative_mul,
    Finset.sum_add_distrib]
  rw [add_comm]

private lemma dU_C (p : Polynomial ℚ) :
    dU (PowerSeries.C p) = PowerSeries.C p.derivative := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n <;> simp [coeff_dU]

private lemma dU_X : dU (PowerSeries.X : PowerSeries (Polynomial ℚ)) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | n <;> simp [coeff_dU, PowerSeries.coeff_X]

private lemma dU_one : dU (1 : PowerSeries (Polynomial ℚ)) = 0 := by
  rw [← map_one PowerSeries.C, dU_C, Polynomial.derivative_one, map_zero]

private lemma ps_derivative_mul (f g : PowerSeries (Polynomial ℚ)) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + PowerSeries.derivative f * g := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, map_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h1 : ∀ k ∈ range n,
      PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) g * ((n + 1 : ℕ) : Polynomial ℚ) =
      PowerSeries.coeff (k + 1) f * (PowerSeries.coeff (n - k) g * ((n - k : ℕ) : Polynomial ℚ)) +
      (PowerSeries.coeff (k + 1) f * ((k + 1 : ℕ) : Polynomial ℚ)) *
        PowerSeries.coeff (n - k) g := by
    intro k hk
    have hkn : k < n := Finset.mem_range.1 hk
    have hsum : ((n + 1 : ℕ) : Polynomial ℚ) =
        ((n - k : ℕ) : Polynomial ℚ) + ((k + 1 : ℕ) : Polynomial ℚ) := by
      have : n + 1 = (n - k) + (k + 1) := by omega
      exact_mod_cast this
    rw [hsum]; ring
  rw [← Nat.cast_succ, add_mul, add_mul, Finset.sum_mul]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hL : ∑ x ∈ range (n + 1),
      PowerSeries.coeff x f * (PowerSeries.coeff (n - x + 1) g * ((n - x + 1 : ℕ) : Polynomial ℚ)) =
      PowerSeries.coeff 0 f * (PowerSeries.coeff (n + 1) g * ((n + 1 : ℕ) : Polynomial ℚ)) +
      ∑ k ∈ range n, PowerSeries.coeff (k + 1) f *
        (PowerSeries.coeff (n - k) g * ((n - k : ℕ) : Polynomial ℚ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hcongr : ∀ k ∈ range n, n - (k + 1) + 1 = n - k := fun k hk => by
      have := Finset.mem_range.1 hk; omega
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hcongr k hk]
  have hR : ∑ x ∈ range (n + 1),
      (PowerSeries.coeff (x + 1) f * ((x + 1 : ℕ) : Polynomial ℚ)) * PowerSeries.coeff (n - x) g =
      (∑ k ∈ range n, (PowerSeries.coeff (k + 1) f * ((k + 1 : ℕ) : Polynomial ℚ)) *
        PowerSeries.coeff (n - k) g) +
      (PowerSeries.coeff (n + 1) f * ((n + 1 : ℕ) : Polynomial ℚ)) * PowerSeries.coeff 0 g := by
    rw [Finset.sum_range_succ, Nat.sub_self]
  simp only [← Nat.cast_succ]
  rw [hL, hR]
  ring

private noncomputable def pdeOp (f : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  let u : Polynomial ℚ := Polynomial.X
  let x : Polynomial ℚ := 1 - u ^ 2
  PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.derivative f +
    PowerSeries.C (u * x) * PowerSeries.X * dU f

private lemma pdeOp_add (f g : PowerSeries (Polynomial ℚ)) :
    pdeOp (f + g) = pdeOp f + pdeOp g := by
  simp only [pdeOp, map_add, dU_add]; ring

private lemma pdeOp_sub (f g : PowerSeries (Polynomial ℚ)) :
    pdeOp (f - g) = pdeOp f - pdeOp g := by
  simp only [pdeOp, map_sub, dU_sub]; ring

private lemma pdeOp_mul (f g : PowerSeries (Polynomial ℚ)) :
    pdeOp (f * g) = f * pdeOp g + pdeOp f * g := by
  simp only [pdeOp, ps_derivative_mul, dU_mul]; ring

private lemma pdeOp_E :
    let u : Polynomial ℚ := Polynomial.X
    let E := PowerSeries.rescale (2 * u) (PowerSeries.exp (Polynomial ℚ))
    pdeOp E = PowerSeries.C (2 * u) * PowerSeries.X * E := by
  intro u E
  have hcoeffE : ∀ n : ℕ, PowerSeries.coeff n E =
      Polynomial.C ((n.factorial : ℚ)⁻¹) * (2 * u) ^ n := by
    intro n
    simp only [E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    rw [mul_comm, Polynomial.algebraMap_eq, one_div]
  have hEz : PowerSeries.derivative E = PowerSeries.C (2 * u) * E := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, hcoeffE (n + 1), hcoeffE n,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ', Polynomial.C_mul]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h1 : (((n + 1 : ℕ) : Polynomial ℚ)) * Polynomial.C (((n + 1 : ℕ) : ℚ)⁻¹) = 1 := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, mul_inv_cancel₀ hne, map_one]
    rw [← Nat.cast_succ]
    calc (Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * Polynomial.C (n.factorial : ℚ)⁻¹ *
            (2 * u * (2 * u) ^ n)) * (((n + 1 : ℕ) : Polynomial ℚ))
        = ((((n + 1 : ℕ) : Polynomial ℚ)) * Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹) *
            (2 * u * (Polynomial.C (n.factorial : ℚ)⁻¹ * (2 * u) ^ n)) := by ring
      _ = 2 * u * (Polynomial.C (n.factorial : ℚ)⁻¹ * (2 * u) ^ n) := by rw [h1, one_mul]
  have hEu : dU E = PowerSeries.C 2 * PowerSeries.X * E := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_dU, hcoeffE n]
    rcases n with _ | n
    · simp
    · rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        show (2 * u).derivative = 2 by simp [u], Nat.factorial_succ, Nat.cast_mul, mul_inv,
        mul_assoc (PowerSeries.C 2), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        hcoeffE n]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h1 : Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * (((n + 1 : ℕ) : Polynomial ℚ)) = 1 := by
        rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, inv_mul_cancel₀ hne, map_one]
      rw [Polynomial.C_mul]
      calc Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * Polynomial.C (n.factorial : ℚ)⁻¹ *
            (((n + 1 : ℕ) : Polynomial ℚ) * (2 * u) ^ n * 2)
          = (Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * (((n + 1 : ℕ) : Polynomial ℚ))) *
              (2 * (Polynomial.C (n.factorial : ℚ)⁻¹ * (2 * u) ^ n)) := by ring
        _ = 2 * (Polynomial.C (n.factorial : ℚ)⁻¹ * (2 * u) ^ n) := by rw [h1, one_mul]
  dsimp only [pdeOp]
  rw [hEz, hEu]
  have hC : PowerSeries.C (u * (1 - u ^ 2)) * PowerSeries.C (2 : Polynomial ℚ) =
      PowerSeries.C (1 - u ^ 2) * PowerSeries.C (2 * u) := by
    rw [← map_mul, ← map_mul]; congr 1; ring
  calc PowerSeries.X * (1 - PowerSeries.C (1 - u ^ 2) * PowerSeries.X) *
          (PowerSeries.C (2 * u) * E) +
        PowerSeries.C (u * (1 - u ^ 2)) * PowerSeries.X *
          (PowerSeries.C 2 * PowerSeries.X * E)
      = PowerSeries.C (2 * u) * PowerSeries.X * E +
        (PowerSeries.C (u * (1 - u ^ 2)) * PowerSeries.C 2 -
          PowerSeries.C (1 - u ^ 2) * PowerSeries.C (2 * u)) *
          (PowerSeries.X * PowerSeries.X * E) := by ring
    _ = PowerSeries.C (2 * u) * PowerSeries.X * E := by rw [hC, sub_self, zero_mul, add_zero]

private lemma pdeOp_F :
    let u : Polynomial ℚ := Polynomial.X
    let x : Polynomial ℚ := 1 - u ^ 2
    let F := PowerSeries.map (Polynomial.compRingHom x) series
    pdeOp F = F + PowerSeries.C x * PowerSeries.X ^ 2 := by
  intro u x F
  have hcoeffF : ∀ n : ℕ, PowerSeries.coeff n F =
      if 2 ≤ n then (pgf n).comp x else 0 := by
    intro n
    simp only [F, series, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs
    · rfl
    · simp
  have hdx : x.derivative = -(2 * u) := by
    simp [x, u]
    ring
  refine PowerSeries.ext fun n => ?_
  have hcoeff_pde : PowerSeries.coeff n (pdeOp F) =
      (n : Polynomial ℚ) * PowerSeries.coeff n F -
      x * ((n - 1 : ℕ) : Polynomial ℚ) * PowerSeries.coeff (n - 1) F +
      (u * x) * (PowerSeries.coeff (n - 1) F).derivative := by
    dsimp only [pdeOp]
    rw [map_add]
    have h1 : PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) *
          PowerSeries.derivative F =
        PowerSeries.X * PowerSeries.derivative F -
          PowerSeries.C x * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative F)) := by
      ring
    rw [h1, map_sub]
    rcases n with _ | n
    · simp only [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, mul_assoc,
        Nat.cast_zero, zero_mul, Nat.zero_sub]
      have hF0 : PowerSeries.coeff 0 F = 0 := by simp [hcoeffF]
      rw [hF0, Polynomial.derivative_zero, mul_zero, sub_self, zero_add]
    · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_C_mul, mul_assoc, coeff_dU, Nat.add_sub_cancel]
      rcases n with _ | n
      · simp only [PowerSeries.coeff_zero_X_mul, mul_zero, Nat.cast_zero, zero_mul, sub_zero]
        ring
      · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast
        ring
  rw [hcoeff_pde, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | n
  · -- `n = 0`
    simp [hcoeffF]
  · -- `n = 1`
    simp [hcoeffF]
  · -- `n = 2`
    simp [hcoeffF, pgf_two]
    ring
  · -- `n + 3 ≥ 3`
    have hge2 : 2 ≤ n + 2 := by omega
    have hge3 : 2 ≤ n + 3 := by omega
    simp only [hcoeffF, hge2, hge3, ↓reduceIte, Nat.add_sub_cancel, show n + 3 ≠ 2 by omega,
      mul_zero, add_zero]
    rw [Polynomial.derivative_comp, hdx]
    have hrec := congrArg (fun p => p.comp x) (pgf_succ (n + 2) hge2)
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp] at hrec
    rw [hrec]
    have hn2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hC1 : ((n + 2 : ℕ) : Polynomial ℚ) * Polynomial.C (2 / ((n + 2 : ℕ) : ℚ)) = 2 := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, mul_div_cancel₀ _ hn2, map_ofNat]
    have hux : u * x * -(2 * u) = -2 * x * (1 - x) := by simp only [x]; ring
    have hnat : ((n + 3 : ℕ) : Polynomial ℚ) = ((n + 2 : ℕ) : Polynomial ℚ) + 1 := by
      push_cast; ring
    rw [hnat]
    calc (((n + 2 : ℕ) : Polynomial ℚ) + 1) *
            (x * (pgf (n + 2)).comp x +
              Polynomial.C (2 / ((n + 2 : ℕ) : ℚ)) * x * (1 - x) *
                (pgf (n + 2)).derivative.comp x) -
          x * ((n + 2 : ℕ) : Polynomial ℚ) * (pgf (n + 2)).comp x +
          u * x * (-(2 * u) * (pgf (n + 2)).derivative.comp x)
        = x * (pgf (n + 2)).comp x +
          Polynomial.C (2 / ((n + 2 : ℕ) : ℚ)) * x * (1 - x) *
            (pgf (n + 2)).derivative.comp x +
          (((n + 2 : ℕ) : Polynomial ℚ) * Polynomial.C (2 / ((n + 2 : ℕ) : ℚ))) *
            x * (1 - x) * (pgf (n + 2)).derivative.comp x +
          (u * x * -(2 * u)) * (pgf (n + 2)).derivative.comp x := by ring
      _ = x * (pgf (n + 2)).comp x +
          Polynomial.C (2 / ((n + 2 : ℕ) : ℚ)) * x * (1 - x) *
            (pgf (n + 2)).derivative.comp x := by rw [hC1, hux]; ring

end Helpers

/-- **Probability of one ranked shape** (Disanto and Wiehe, equation (2)). For every
$m\ge 0$, let $t$ be an unordered ranked shape on $m+1$ leaves with $c$ cherries. Under random
joining the probability that the labeled history projects to this particular shape is
$2^{m-c}/m!$. The ranks of the $m$ internal vertices are retained; leaf labels are forgotten. -/
public theorem shapeProbability (m : ℕ) (t : RankedTreeShape (m + 1) 1) :
    ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}).toReal =
      (2 : ℝ) ^ (m - t.cherries) / m.factorial := by
  classical
  let s : Finset (RankedHistory (m + 1)) :=
    Finset.univ.filter (fun h : RankedHistory (m + 1) => h.rankedTreeShape = t)
  have hs : (s : Set (RankedHistory (m + 1))) =
      {h : RankedHistory (m + 1) | h.rankedTreeShape = t} := by
    ext h; simp [s]
  rw [← hs, ← MeasureTheory.sum_measure_singleton]
  simp_rw [randomJoining_singleton_eq_inv, ← card_rankedHistory]
  simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv]
  obtain ⟨h0, rfl⟩ := rankedTreeShape_surjective m t
  have hle : h0.rankedTreeShape.cherries ≤ m := by
    rw [RankedHistory.cherries_rankedTreeShape]; exact cherries_le_pred h0
  have hfib : (s.card : ℝ) * (2 : ℝ) ^ h0.rankedTreeShape.cherries = ((m + 1).factorial : ℝ) := by
    exact_mod_cast card_fiber_rankedTreeShape_mul h0.rankedTreeShape
  have htot : (Fintype.card (RankedHistory (m + 1)) : ℝ) * (2 : ℝ) ^ m =
      ((m + 1).factorial : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast card_rankedHistory_mul_two_pow (m + 1)
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ h0.rankedTreeShape.cherries *
      (2 : ℝ) ^ (m - h0.rankedTreeShape.cherries) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hfac_ne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have hm_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2c_ne : (2 : ℝ) ^ h0.rankedTreeShape.cherries ≠ 0 := by positivity
  have hcard_ne : (Fintype.card (RankedHistory (m + 1)) : ℝ) ≠ 0 := by
    intro h0'; rw [h0', zero_mul] at htot; exact mul_ne_zero hfac_ne hm_ne htot.symm
  rw [← div_eq_mul_inv, div_eq_div_iff hcard_ne hm_ne]
  apply mul_left_cancel₀ h2c_ne
  calc (2 : ℝ) ^ h0.rankedTreeShape.cherries * ((s.card : ℝ) * (m.factorial : ℝ))
      = ((s.card : ℝ) * (2 : ℝ) ^ h0.rankedTreeShape.cherries) * (m.factorial : ℝ) := by ring
    _ = ((m + 1).factorial : ℝ) * (m.factorial : ℝ) := by rw [hfib]
    _ = (Fintype.card (RankedHistory (m + 1)) : ℝ) * (2 : ℝ) ^ m := htot.symm
    _ = (2 : ℝ) ^ h0.rankedTreeShape.cherries *
          ((2 : ℝ) ^ (m - h0.rankedTreeShape.cherries) *
            (Fintype.card (RankedHistory (m + 1)) : ℝ)) := by rw [hpow]; ring

/-- **Weighted cherry generating function** (Disanto and Wiehe, Proposition 2, equation (7)).
Let $F(x,z)$ mark cherries by $x$ and leaf sizes $n\ge 2$ by $z$, weighting shapes by their
random-joining probabilities. Set $x=1-u^2$ and $E=\exp(2uz)$. Then

$$
F(1-u^2,z)\big((u-1)E+1+u\big)=z(1-u^2)(E-1).
$$

This formal series identity over $\mathbb{Q}[u]$ clears the denominator without choosing an
analytic branch or dividing at $x=1$. -/
public theorem weightedSeries_closedForm :
    let u : Polynomial ℚ := Polynomial.X
    let x := 1 - u ^ 2
    let E := PowerSeries.rescale (2 * u) (PowerSeries.exp (Polynomial ℚ))
    let F := PowerSeries.map (Polynomial.compRingHom x) series
    F * (PowerSeries.C (u - 1) * E + PowerSeries.C (1 + u)) =
      PowerSeries.X * PowerSeries.C x * (E - 1) := by
  intro u x E F
  set A : PowerSeries (Polynomial ℚ) := PowerSeries.C (u - 1) * E + PowerSeries.C (1 + u)
  set B : PowerSeries (Polynomial ℚ) := PowerSeries.X * PowerSeries.C x * (E - 1)
  -- Compute `pdeOp A` and `pdeOp B`
  have hDA : pdeOp A =
      PowerSeries.C (u * x) * PowerSeries.X * (E + 1) +
        PowerSeries.C (2 * u * (u - 1)) * PowerSeries.X * E := by
    have hC1 : pdeOp (PowerSeries.C (u - 1)) = PowerSeries.C (u * x) * PowerSeries.X := by
      dsimp only [pdeOp]
      rw [PowerSeries.derivative_C, dU_C]
      have : (u - 1).derivative = 1 := by simp [u]
      rw [this, map_one, mul_zero, zero_add, mul_one]
    have hC2 : pdeOp (PowerSeries.C (1 + u)) = PowerSeries.C (u * x) * PowerSeries.X := by
      dsimp only [pdeOp]
      rw [PowerSeries.derivative_C, dU_C]
      have : (1 + u).derivative = 1 := by simp [u]
      rw [this, map_one, mul_zero, zero_add, mul_one]
    dsimp only [A]
    rw [pdeOp_add, pdeOp_mul, hC1, hC2, pdeOp_E]
    have hmul : PowerSeries.C (u - 1) * PowerSeries.C (2 * u) =
        PowerSeries.C (2 * u * (u - 1)) := by rw [← map_mul]; congr 1; ring
    calc PowerSeries.C (u - 1) * (PowerSeries.C (2 * u) * PowerSeries.X * E) +
          PowerSeries.C (u * x) * PowerSeries.X * E +
          PowerSeries.C (u * x) * PowerSeries.X
        = PowerSeries.C (u * x) * PowerSeries.X * (E + 1) +
          (PowerSeries.C (u - 1) * PowerSeries.C (2 * u)) * PowerSeries.X * E := by ring
      _ = PowerSeries.C (u * x) * PowerSeries.X * (E + 1) +
          PowerSeries.C (2 * u * (u - 1)) * PowerSeries.X * E := by rw [hmul]
  have hDB : pdeOp B =
      (PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.C x +
        PowerSeries.C (-2 * u ^ 2 * x) * PowerSeries.X ^ 2) * (E - 1) +
        PowerSeries.C (2 * u * x) * PowerSeries.X ^ 2 * E := by
    have hDX : pdeOp (PowerSeries.X : PowerSeries (Polynomial ℚ)) =
        PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) := by
      dsimp only [pdeOp]
      rw [PowerSeries.derivative_X, dU_X, mul_one, mul_zero, add_zero]
    have hDCx : pdeOp (PowerSeries.C x) = PowerSeries.C (-2 * u ^ 2 * x) * PowerSeries.X := by
      dsimp only [pdeOp]
      rw [PowerSeries.derivative_C, dU_C]
      have hx' : x.derivative = -(2 * u) := by
        simp [x, u]
        ring
      rw [hx', mul_zero, zero_add, mul_right_comm, ← map_mul]
      congr 2; ring
    have hDE1 : pdeOp (E - 1) = PowerSeries.C (2 * u) * PowerSeries.X * E := by
      have hD1 : pdeOp (1 : PowerSeries (Polynomial ℚ)) = 0 := by
        dsimp only [pdeOp]; rw [PowerSeries.derivative_one, dU_one, mul_zero, mul_zero, add_zero]
      rw [pdeOp_sub, pdeOp_E, hD1, sub_zero]
    dsimp only [B]
    rw [pdeOp_mul, pdeOp_mul, hDX, hDCx, hDE1]
    have hC : PowerSeries.C x * PowerSeries.C (2 * u) = PowerSeries.C (2 * u * x) := by
      rw [← map_mul]; congr 1; ring
    calc PowerSeries.X * PowerSeries.C x * (PowerSeries.C (2 * u) * PowerSeries.X * E) +
          (PowerSeries.X * (PowerSeries.C (-2 * u ^ 2 * x) * PowerSeries.X) +
            PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.C x) * (E - 1)
        = (PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) * PowerSeries.C x +
            PowerSeries.C (-2 * u ^ 2 * x) * PowerSeries.X ^ 2) * (E - 1) +
          (PowerSeries.C x * PowerSeries.C (2 * u)) * PowerSeries.X ^ 2 * E := by ring
      _ = _ := by rw [hC]
  -- Algebraic identity: `A * pdeOp B - B * pdeOp A = A * B + A ^ 2 * C x * X ^ 2`
  have hAB : A * pdeOp B - B * pdeOp A = A * B + A ^ 2 * PowerSeries.C x * PowerSeries.X ^ 2 := by
    rw [hDA, hDB]
    dsimp only [A, B]
    -- Expand both sides as polynomials in `E` and `X` with `PowerSeries.C` coefficients
    have hcoef1 : (u - 1) * (-(x * x) + -2 * u ^ 2 * x + 2 * u * x) -
        x * (u * x + 2 * u * (u - 1)) = (u - 1) ^ 2 * x := by simp only [x]; ring
    have hcoef2 : (u - 1) * (x * x - -2 * u ^ 2 * x) +
        (1 + u) * (-(x * x) + -2 * u ^ 2 * x + 2 * u * x) +
        x * (u * x + 2 * u * (u - 1)) - x * (u * x) = 2 * (u - 1) * (1 + u) * x := by
      simp only [x]; ring
    have hcoef3 : (1 + u) * (x * x - -2 * u ^ 2 * x) + x * (u * x) = (1 + u) ^ 2 * x := by
      simp only [x]; ring
    have hC1 : PowerSeries.C ((u - 1) * (-(x * x) + -2 * u ^ 2 * x + 2 * u * x) -
        x * (u * x + 2 * u * (u - 1))) = PowerSeries.C ((u - 1) ^ 2 * x) := congrArg _ hcoef1
    have hC2 : PowerSeries.C ((u - 1) * (x * x - -2 * u ^ 2 * x) +
        (1 + u) * (-(x * x) + -2 * u ^ 2 * x + 2 * u * x) +
        x * (u * x + 2 * u * (u - 1)) - x * (u * x)) =
        PowerSeries.C (2 * (u - 1) * (1 + u) * x) := congrArg _ hcoef2
    have hC3 : PowerSeries.C ((1 + u) * (x * x - -2 * u ^ 2 * x) + x * (u * x)) =
        PowerSeries.C ((1 + u) ^ 2 * x) := congrArg _ hcoef3
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat] at hC1 hC2 hC3 ⊢
    linear_combination
      (PowerSeries.X ^ 2 * E ^ 2) * hC1 + (PowerSeries.X ^ 2 * E) * hC2 +
      PowerSeries.X ^ 2 * hC3
  -- Let `Q = F * A - B`; then `A * (pdeOp Q - Q) = Q * pdeOp A`
  set Q : PowerSeries (Polynomial ℚ) := F * A - B
  have hQ_pde : A * (pdeOp Q - Q) = Q * pdeOp A := by
    have hDQ : pdeOp Q = F * pdeOp A + pdeOp F * A - pdeOp B := by
      dsimp only [Q]; rw [pdeOp_sub, pdeOp_mul]
    rw [hDQ, pdeOp_F]
    dsimp only [Q]
    linear_combination -hAB
  -- Show `coeff n Q = 0` for all `n` by strong induction
  have hE0 : PowerSeries.coeff 0 E = 1 := by
    simp [E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hA0 : PowerSeries.coeff 0 A = 2 * u := by
    simp only [A, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_C, hE0, mul_one]
    ring
  have hDA0 : PowerSeries.coeff 0 (pdeOp A) = 0 := by
    rw [hDA]; simp
  have hF0 : PowerSeries.coeff 0 F = 0 := by simp [F, series]
  have hF1 : PowerSeries.coeff 1 F = 0 := by simp [F, series]
  have hQ_zero : ∀ n : ℕ, PowerSeries.coeff n Q = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | n
      · -- `n = 0`
        simp only [Q, B, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, sub_zero]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hF0, zero_mul]
      · -- `n = 1`
        have hB1 : PowerSeries.coeff 1 B = 0 := by
          simp only [B, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
            map_sub, hE0, PowerSeries.coeff_zero_eq_constantCoeff, map_one, sub_self, mul_zero]
        rw [show Q = F * A - B from rfl, map_sub, hB1, sub_zero, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            PowerSeries.coeff i F * PowerSeries.coeff j A)]
        simp [Finset.sum_range_succ, hF0, hF1]
      · -- `n + 2 ≥ 2`
        have hQ_lt : ∀ k < n + 2, PowerSeries.coeff k Q = 0 := ih
        have hRHS0 : PowerSeries.coeff (n + 2) (Q * pdeOp A) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          by_cases hp2 : p.2 = 0
          · rw [hp2, hDA0, mul_zero]
          · rw [hQ_lt p.1 (by omega), zero_mul]
        have hDQ_lt : ∀ k < n + 2, PowerSeries.coeff k (pdeOp Q - Q) = 0 := by
          intro k hk
          rw [map_sub, hQ_lt k hk, sub_zero]
          dsimp only [pdeOp]
          rw [map_add]
          have h1 : PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) *
                PowerSeries.derivative Q =
              PowerSeries.X * PowerSeries.derivative Q -
                PowerSeries.C x * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative Q)) := by
            ring
          rw [h1, map_sub]
          rcases k with _ | k
          · simp
          · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
              PowerSeries.coeff_C_mul, mul_assoc, coeff_dU, hQ_lt (k + 1) hk, mul_zero,
              hQ_lt k (by omega), map_zero]
            rcases k with _ | k
            · simp
            · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
                hQ_lt (k + 1) (by omega)]
        have hDQ_n : PowerSeries.coeff (n + 2) (pdeOp Q - Q) =
            ((n + 1 : ℕ) : Polynomial ℚ) * PowerSeries.coeff (n + 2) Q := by
          rw [map_sub]
          dsimp only [pdeOp]
          rw [map_add]
          have h1 : PowerSeries.X * (1 - PowerSeries.C x * PowerSeries.X) *
                PowerSeries.derivative Q =
              PowerSeries.X * PowerSeries.derivative Q -
                PowerSeries.C x * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative Q)) := by
            ring
          rw [h1, map_sub]
          simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
            PowerSeries.coeff_C_mul, mul_assoc, coeff_dU, hQ_lt (n + 1) (by omega),
            map_zero, mul_zero, add_zero]
          push_cast
          ring
        have hLHS : PowerSeries.coeff (n + 2) (A * (pdeOp Q - Q)) =
            (2 * u) * (((n + 1 : ℕ) : Polynomial ℚ) * PowerSeries.coeff (n + 2) Q) := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j (pdeOp Q - Q))]
          rw [Finset.sum_range_succ']
          have hrest : ∑ k ∈ range (n + 2),
              PowerSeries.coeff (k + 1) A * PowerSeries.coeff (n + 2 - (k + 1)) (pdeOp Q - Q) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hk' := Finset.mem_range.1 hk
              rw [hDQ_lt (n + 2 - (k + 1)) (by omega), mul_zero]
          rw [hrest, zero_add, Nat.sub_zero, hA0, hDQ_n]
        have heq := congrArg (PowerSeries.coeff (n + 2)) hQ_pde
        rw [hLHS, hRHS0] at heq
        have h2u_ne : (2 * u : Polynomial ℚ) ≠ 0 := by
          intro h0
          have := congrArg (fun p => p.coeff 1) h0
          simp [u] at this
        have hn1_ne : ((n + 1 : ℕ) : Polynomial ℚ) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero n
        exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left h2u_ne)).resolve_left hn1_ne
  exact sub_eq_zero.mp (PowerSeries.ext hQ_zero)

/-- For $n>2$ leaves the mean number of cherries under random joining is $n/3$. Equivalently,
the average of the cherry count over the equiprobable ranked labeled histories is $n/3$
(Disanto and Wiehe, §3.1.2, p. 11). -/
public theorem mean_cherries (n : ℕ) (hn : 2 < n) :
    (∑ h : RankedHistory n, (h.cherries : ℚ)) / Fintype.card (RankedHistory n) = (n : ℚ) / 3 := by
  rw [← pgf_deriv_eval_one n]
  exact pgf_deriv_eval_one_eq n hn

/-- For $n>6$ leaves the number of cherries under random joining has variance $2n/45$:
the mean squared deviation from $n/3$ over the equiprobable ranked labeled histories is $2n/45$
(Disanto and Wiehe, §3.1.2, p. 12). -/
public theorem variance_cherries (n : ℕ) (hn : 6 < n) :
    (∑ h : RankedHistory n, ((h.cherries : ℚ) - (n : ℚ) / 3) ^ 2) /
      Fintype.card (RankedHistory n) = 2 * (n : ℚ) / 45 := by
  have hmean := mean_cherries n (by omega)
  have hfac2 := pgf_deriv2_eval_one_eq n (by omega)
  rw [pgf_deriv2_eval_one] at hfac2
  have hc : (Fintype.card (RankedHistory n) : ℚ) ≠ 0 := by
    have h := card_rankedHistory_mul_two_pow n
    have hpos : 0 < n.factorial * (n - 1).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have h0 : Fintype.card (RankedHistory n) ≠ 0 := by
      intro hz; rw [hz, zero_mul] at h; omega
    exact_mod_cast h0
  have hexp : (∑ h : RankedHistory n, ((h.cherries : ℚ) - (n : ℚ) / 3) ^ 2) =
      (∑ h : RankedHistory n, (h.cherries : ℚ) * ((h.cherries : ℚ) - 1)) +
      (1 - 2 * (n : ℚ) / 3) * (∑ h : RankedHistory n, (h.cherries : ℚ)) +
      ((n : ℚ) / 3) ^ 2 * (Fintype.card (RankedHistory n) : ℚ) := by
    have hterm : ∀ h : RankedHistory n,
        ((h.cherries : ℚ) - (n : ℚ) / 3) ^ 2 =
          (h.cherries : ℚ) * ((h.cherries : ℚ) - 1) +
          (1 - 2 * (n : ℚ) / 3) * (h.cherries : ℚ) + ((n : ℚ) / 3) ^ 2 := fun h => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm ((Fintype.card (RankedHistory n) : ℚ))]
  rw [hexp, add_div, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hc, hfac2, hmean]
  ring

/-- **Coincidence from the cherry polynomial** (Disanto and Wiehe, Proposition 1).
For $n\ge 2$, let $G_n(x)$ be the probability generating polynomial of the number of cherries
under random joining on $n$ leaves. The probability $p_n$ that two independent draws have the
same unordered ranked shape is

$$
p_n=\frac{2^{n-1}}{(n-1)!}\,G_n(1/2).
$$ -/
public theorem coincidence_eq_eval (n : ℕ) (hn : 2 ≤ n) :
    coincidence n = (2 : ℚ) ^ (n - 1) / (n - 1).factorial * (pgf n).eval (1 / 2) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- Pass to `ℝ` and use `coincidence_eq_sum_sq` + `shapeProbability`
  suffices hR : (coincidence (m + 1) : ℝ) =
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (((pgf (m + 1)).eval (1 / 2) : ℚ) : ℝ) by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hR
  have hsq := congrArg ENNReal.toReal (coincidence_eq_sum_sq m)
  have hcoinc_nn : 0 ≤ (coincidence (m + 1) : ℝ) := by
    unfold coincidence
    positivity
  rw [ENNReal.toReal_ofReal hcoinc_nn, ENNReal.toReal_sum (fun t _ =>
    ENNReal.pow_ne_top (MeasureTheory.measure_ne_top _ _))] at hsq
  rw [hsq]
  let S : Finset (RankedTreeShape (m + 1) 1) :=
    Finset.univ.image (fun h : RankedHistory (m + 1) => h.rankedTreeShape)
  have hterm : ∀ t ∈ S,
      (((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}) ^ 2).toReal =
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
        (((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}).toReal *
          ((1 / 2 : ℝ) ^ t.cherries)) := by
    intro t ht
    rw [ENNReal.toReal_pow, pow_two, shapeProbability m t]
    obtain ⟨h0, -, rfl⟩ := mem_image.1 ht
    have hle : h0.rankedTreeShape.cherries ≤ m := by
      rw [RankedHistory.cherries_rankedTreeShape]; exact cherries_le_pred h0
    have hpow : (2 : ℝ) ^ (m - h0.rankedTreeShape.cherries) =
        (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ h0.rankedTreeShape.cherries := by
      have h1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - h0.rankedTreeShape.cherries) *
          (2 : ℝ) ^ h0.rankedTreeShape.cherries := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [h1, one_div, inv_pow]
      have h2ne : (2 : ℝ) ^ h0.rankedTreeShape.cherries ≠ 0 := by positivity
      field_simp [h2ne]
    rw [hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  -- Rewrite `∑ t ∈ S, P(t) * (1/2)^t.cherries` as `(pgf (m + 1)).eval (1/2)`
  have hsum_fib : (∑ t ∈ S,
      ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}).toReal *
        (1 / 2 : ℝ) ^ t.cherries) =
      ∑ h : RankedHistory (m + 1),
        (1 / (Fintype.card (RankedHistory (m + 1)) : ℝ)) * (1 / 2 : ℝ) ^ h.cherries := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : RankedHistory (m + 1) => h.rankedTreeShape)
      (fun h _ => mem_image_of_mem _ (mem_univ h))]
    refine Finset.sum_congr rfl fun t _ => ?_
    let fib := univ.filter (fun h : RankedHistory (m + 1) => h.rankedTreeShape = t)
    have hfib_set : (fib : Set (RankedHistory (m + 1))) =
        {h : RankedHistory (m + 1) | h.rankedTreeShape = t} := by
      ext h; simp [fib]
    have hmeas :
        ((randomJoining (m + 1)) {h : RankedHistory (m + 1) | h.rankedTreeShape = t}).toReal =
        (fib.card : ℝ) * (1 / (Fintype.card (RankedHistory (m + 1)) : ℝ)) := by
      rw [← hfib_set, ← MeasureTheory.sum_measure_singleton]
      simp_rw [randomJoining_singleton_eq_inv, ← card_rankedHistory]
      simp [ENNReal.toReal_mul, ENNReal.toReal_inv, one_div]
    rw [hmeas]
    have hconst : (∑ h ∈ fib, (1 / (Fintype.card (RankedHistory (m + 1)) : ℝ)) *
        (1 / 2 : ℝ) ^ h.cherries) =
        ∑ _h ∈ fib, (1 / (Fintype.card (RankedHistory (m + 1)) : ℝ)) *
          (1 / 2 : ℝ) ^ t.cherries :=
      Finset.sum_congr rfl fun h hh => by
        simp only [fib, mem_filter, mem_univ, true_and] at hh
        rw [← hh, RankedHistory.cherries_rankedTreeShape]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_fib]
  simp only [pgf, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

end WantedExt.Biology.RankedTreeCherriesWanted
