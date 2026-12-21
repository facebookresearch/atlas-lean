/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.List.GetD


/-!
# Rankings and labeled histories

`Domains.Biology.PopulationGenetics.RankedGeneTree.rankings_equiv_labeledHistories`
for `n ≥ 2` relates pair-merger rankings to linear extensions of their internal clades.
Creation indices give an injection. Surjectivity follows by comparing the total cardinalities
using the existing recurrence for binary labeled histories.

## Main results

* `Domains.Biology.PopulationGenetics.RankedGeneTree.rankings_equiv_labeledHistories`
  identifies each internal clade with its zero-based merger index.

## References

The bijection is derived here. For the motivating discussion of summing over rankings of
an unranked topology, see the section “Computing probabilities of unranked gene tree
topologies” in the following reference.

* [T. Stadler and J. H. Degnan, *A polynomial time algorithm for calculating the
  probability of a ranked gene tree given a species tree* (Algorithms for Molecular Biology
  7, 7 (2012), “Computing probabilities of unranked gene tree topologies”)][StadlerDegnan2012]

-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Coalescent.MultifurcatingHistories
open Finset

variable {n : ℕ}

private theorem mem_topology_iff {n : ℕ} (h : RankedHistory n) (hn : 0 < n)
    (B : Finset (Fin n)) : B ∈ topology h ↔ ∃ t < n, B ∈ blocksAfter h t := by
  rw [topology_eq_cladesAlong]
  simp only [cladesAlong, mem_biUnion, mem_range, mergeAlong_singletons, List.mem_toFinset]
  have he : n - 1 + 1 = n := by omega
  rw [he]

private theorem creation_exists {n : ℕ} (h : RankedHistory n) (hn : 0 < n)
    (B : internalNodes (topology h)) :
    ∃ j < n - 1, B.val ∈ blocksAfter h (j + 1) ∧ B.val ∉ blocksAfter h j := by
  have hb := (mem_internalNodes.mp B.property).1
  have hc := (mem_internalNodes.mp B.property).2
  have hex := (mem_topology_iff h hn B.val).mp hb
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  change t < n ∧ B.val ∈ blocksAfter h t at ht
  have hz : t ≠ 0 := by
    intro hz
    have hm : B.val ∈ (partitionsOf h).getD 0 ∅ := by
      rw [partitionsOf_getD h hn, List.mem_toFinset]
      simpa [t, hz] using ht.2
    rw [partitionsOf_getD_zero] at hm
    obtain ⟨a, _, ha⟩ := mem_image.mp hm
    rw [← ha, card_singleton] at hc
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
  refine ⟨j, by omega, ?_, ?_⟩
  · rw [hj] at ht
    exact ht.2
  · intro hm
    have hm' : j < n ∧ B.val ∈ blocksAfter h j := ⟨by omega, hm⟩
    have hmin := Nat.find_min' hex hm'
    change t ≤ j at hmin
    omega

private theorem internal_card {n : ℕ} (h : RankedHistory n) (hn : 0 < n) :
    Fintype.card (internalNodes (topology h)) = n - 1 := by
  have hb : (univ : Finset (Fin n)) ∈ topology h :=
    (topology_isBinaryHierarchy h hn).1
  have hc := topology_subtreeInternalCount h hn hb
  simpa [subtreeInternalCount] using hc

private theorem creation_unique_at_step {n : ℕ} (h : RankedHistory n) {j : ℕ}
    (hj : j < n - 1) {B C : Finset (Fin n)}
    (hb : B ∈ blocksAfter h (j + 1)) (hb' : B ∉ blocksAfter h j)
    (hc : C ∈ blocksAfter h (j + 1)) (hc' : C ∉ blocksAfter h j) : B = C := by
  have ht : j + 1 < n := by omega
  obtain ⟨X, hx, Y, hy, _, hs⟩ := partitionsOf_getD_succ h ht
  have hB : B ∈ (partitionsOf h).getD (j + 1) ∅ := by
    rw [partitionsOf_getD h ht, List.mem_toFinset]
    exact hb
  have hC : C ∈ (partitionsOf h).getD (j + 1) ∅ := by
    rw [partitionsOf_getD h ht, List.mem_toFinset]
    exact hc
  have hnB : B ∉ (partitionsOf h).getD j ∅ := by
    rw [partitionsOf_getD h (by omega), List.mem_toFinset]
    exact hb'
  have hnC : C ∉ (partitionsOf h).getD j ∅ := by
    rw [partitionsOf_getD h (by omega), List.mem_toFinset]
    exact hc'
  rw [hs] at hB hC
  simp only [mem_insert, mem_erase] at hB hC
  rcases hB with hB | hB
  · rcases hC with hC | hC
    · exact hB.trans hC.symm
    · exact (hnC hC.2.2).elim
  · exact (hnB hB.2.2).elim

private theorem creation_bijection {n : ℕ} (h : RankedHistory n) (hn : 0 < n) :
    ∃ f : internalNodes (topology h) → Fin (Fintype.card (internalNodes (topology h))),
      Function.Bijective f ∧ ∀ B, B.val ∈ blocksAfter h ((f B).val + 1) ∧
        B.val ∉ blocksAfter h (f B).val := by
  classical
  choose c hc using creation_exists h hn
  have he := internal_card h hn
  let f : internalNodes (topology h) → Fin (Fintype.card (internalNodes (topology h))) :=
    fun B => ⟨c B, by rw [he]; exact (hc B).1⟩
  have hf : Function.Injective f := by
    intro B C hBC
    have hij : c B = c C := congrArg Fin.val hBC
    apply Subtype.ext
    exact creation_unique_at_step h (hc B).1 (hc B).2.1 (hc B).2.2
      (hij.symm ▸ (hc C).2.1) (hij.symm ▸ (hc C).2.2)
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩, ?_⟩
  intro B
  exact (hc B).2

private theorem partition_merge {n : ℕ} (p : Finpartition (univ : Finset (Fin n)))
    {X Y : Finset (Fin n)} (hx : X ∈ p.parts) (hy : Y ∈ p.parts) :
    ∃ q : Finpartition (univ : Finset (Fin n)),
      q.parts = insert (X ∪ Y) ((p.parts.erase X).erase Y) := by
  let L := insert (X ∪ Y) ((p.parts.erase X).erase Y)
  have hd : (L : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A ha C hc hac
    change A ∈ L at ha
    change C ∈ L at hc
    simp only [L, mem_insert, mem_erase] at ha hc
    rcases ha with rfl | ha
    · rcases hc with rfl | hc
      · exact (hac rfl).elim
      · exact disjoint_union_left.mpr ⟨p.disjoint hx hc.2.2 hc.2.1.symm,
          p.disjoint hy hc.2.2 hc.1.symm⟩
    · rcases hc with rfl | hc
      · exact disjoint_union_right.mpr ⟨p.disjoint ha.2.2 hx ha.2.1,
          p.disjoint ha.2.2 hy ha.1⟩
      · exact p.disjoint ha.2.2 hc.2.2 hac
  have hs : L.sup id = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨C, hc, ha⟩ := p.exists_mem (mem_univ a)
    rw [mem_sup]
    by_cases hcx : C = X
    · refine ⟨X ∪ Y, mem_insert_self _ _, ?_⟩
      exact mem_union_left Y (hcx ▸ ha)
    by_cases hcy : C = Y
    · refine ⟨X ∪ Y, mem_insert_self _ _, ?_⟩
      exact mem_union_right X (hcy ▸ ha)
    exact ⟨C, mem_insert_of_mem (mem_erase.mpr ⟨hcy, mem_erase.mpr ⟨hcx, hc⟩⟩), ha⟩
  have hn : (∅ : Finset (Fin n)) ∉ L := by
    intro he
    rcases mem_insert.mp he with he | he
    · have heX : X = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have : a ∈ (∅ : Finset (Fin n)) := he ▸ mem_union_left Y ha
        exact notMem_empty a this
      exact p.ne_bot hx heX
    · exact p.bot_notMem (mem_of_mem_erase (mem_of_mem_erase he))
  exact ⟨⟨L, hd.supIndep, hs, hn⟩, rfl⟩

private theorem state_partition {n : ℕ} (h : RankedHistory n) {t : ℕ} (ht : t < n) :
    ∃ p : Finpartition (univ : Finset (Fin n)), p.parts = (partitionsOf h).getD t ∅ := by
  induction t with
  | zero =>
    refine ⟨⊥, ?_⟩
    ext B
    rw [Finpartition.mem_bot_iff, partitionsOf_getD_zero, mem_image]
  | succ t ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    obtain ⟨X, hx, Y, hy, _, hs⟩ := partitionsOf_getD_succ h ht
    obtain ⟨q, hq⟩ := partition_merge p (hp.symm ▸ hx) (hp.symm ▸ hy)
    exact ⟨q, by rw [hq, hp, ← hs]⟩

private theorem state_coarsens {n : ℕ} (h : RankedHistory n) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) {B : Finset (Fin n)}
    (hb : B ∈ (partitionsOf h).getD i ∅) :
    ∃ C ∈ (partitionsOf h).getD j ∅, B ⊆ C := by
  induction j generalizing i B with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact ⟨B, hb, Subset.refl B⟩
  | succ j ih =>
    by_cases hi : i ≤ j
    · obtain ⟨C, hc, hbc⟩ := ih hi (by omega) hb
      obtain ⟨X, hx, Y, hy, _, hs⟩ := partitionsOf_getD_succ h hj
      rw [hs]
      by_cases hcx : C = X
      · exact ⟨X ∪ Y, mem_insert_self _ _, hbc.trans (hcx ▸ subset_union_left)⟩
      by_cases hcy : C = Y
      · exact ⟨X ∪ Y, mem_insert_self _ _, hbc.trans (hcy ▸ subset_union_right)⟩
      exact ⟨C, mem_insert_of_mem (mem_erase.mpr ⟨hcy, mem_erase.mpr ⟨hcx, hc⟩⟩), hbc⟩
    · have he : i = j + 1 := by omega
      subst i
      exact ⟨B, hb, Subset.refl B⟩

private theorem creation_monotone {n : ℕ} (h : RankedHistory n) (hn : 0 < n)
    (f : internalNodes (topology h) → Fin (Fintype.card (internalNodes (topology h))))
    (hc : ∀ B, B.val ∈ blocksAfter h ((f B).val + 1) ∧
      B.val ∉ blocksAfter h (f B).val) : Monotone f := by
  intro B C hBC
  by_contra hnBC
  have hcB : (f B).val + 1 < n := by
    have he := internal_card h hn
    have := (f B).isLt
    omega
  have hcC : (f C).val + 1 ≤ (f B).val + 1 := by
    change ¬ (f B).val ≤ (f C).val at hnBC
    omega
  obtain ⟨D, hd, hCD⟩ := state_coarsens h hcC hcB (by
    rw [partitionsOf_getD h (by omega), List.mem_toFinset]
    exact (hc C).1)
  obtain ⟨p, hp⟩ := state_partition h hcB
  have hb : B.val ∈ p.parts := by
    rw [hp, partitionsOf_getD h hcB, List.mem_toFinset]
    exact (hc B).1
  have hd' : D ∈ p.parts := hp.symm ▸ hd
  obtain ⟨a, ha⟩ := p.nonempty_of_mem_parts hb
  have hBD : B.val = D := p.eq_of_mem_parts hb hd' ha (hCD (hBC ha))
  have hCB : C.val ⊆ B.val := by rwa [← hBD] at hCD
  have he : B = C := Subtype.ext (Subset.antisymm hBC hCB)
  exact hnBC (he ▸ le_rfl)

private theorem creation_labeledHistory {n : ℕ} (h : RankedHistory n) (hn : 0 < n) :
    ∃ f : ↥(labeledHistories (topology h)), ∀ B,
      B.val ∈ blocksAfter h ((f.val B).val + 1) ∧
        B.val ∉ blocksAfter h (f.val B).val := by
  classical
  obtain ⟨f, hf, hc⟩ := creation_bijection h hn
  refine ⟨⟨f, ?_⟩, hc⟩
  exact (FinPoset.mem_linearExtensions _ f).mpr ⟨hf, creation_monotone h hn f hc⟩

private theorem current_rank_lt {n : ℕ} (h : RankedHistory n) (hn : 0 < n)
    {H : Finset (Finset (Fin n))} (hH : topology h = H)
    (f : internalNodes H → Fin (Fintype.card (internalNodes H)))
    (hc : ∀ B, B.val ∈ blocksAfter h ((f B).val + 1) ∧
      B.val ∉ blocksAfter h (f B).val)
    (B : internalNodes H) {t : ℕ} (ht : t < n) (hm : B.val ∈ blocksAfter h t) :
    (f B).val < t := by
  by_contra hnt
  have hj : (f B).val + 1 < n := by
    have he := internal_card h hn
    rw [hH] at he
    have := (f B).isLt
    omega
  have htj : t ≤ (f B).val := by omega
  obtain ⟨D, hd, hBD⟩ := state_coarsens h htj (by omega) (by
    rw [partitionsOf_getD h ht, List.mem_toFinset]
    exact hm)
  obtain ⟨E, he, hDE⟩ := state_coarsens h (Nat.le_succ _) hj hd
  obtain ⟨p, hp⟩ := state_partition h hj
  have hb : B.val ∈ p.parts := by
    rw [hp, partitionsOf_getD h hj, List.mem_toFinset]
    exact (hc B).1
  have he' : E ∈ p.parts := hp.symm ▸ he
  obtain ⟨a, ha⟩ := p.nonempty_of_mem_parts hb
  have hBE : B.val = E := p.eq_of_mem_parts hb he' ha (hDE (hBD ha))
  have hDB : D ⊆ B.val := by rwa [← hBE] at hDE
  have hBD' : B.val = D := Subset.antisymm hBD hDB
  have hb' : B.val ∈ blocksAfter h (f B).val := by
    rw [hBD', ← List.mem_toFinset, ← partitionsOf_getD h (by omega)]
    exact hd
  exact (hc B).2 hb'

private theorem appears_by {n : ℕ} (h₁ h₂ : RankedHistory n) (hn : 0 < n)
    {H : Finset (Finset (Fin n))} (hH₁ : topology h₁ = H)
    (f : internalNodes H → Fin (Fintype.card (internalNodes H)))
    (hc₁ : ∀ B, B.val ∈ blocksAfter h₁ ((f B).val + 1) ∧
      B.val ∉ blocksAfter h₁ (f B).val)
    (hc₂ : ∀ B, B.val ∈ blocksAfter h₂ ((f B).val + 1) ∧
      B.val ∉ blocksAfter h₂ (f B).val)
    {t : ℕ} (ht : t < n) {B : Finset (Fin n)} (hm : B ∈ blocksAfter h₁ t) :
    ∃ s ≤ t, B ∈ (partitionsOf h₂).getD s ∅ := by
  obtain ⟨p, hp⟩ := state_partition h₁ ht
  have hb : B ∈ p.parts := by
    rw [hp, partitionsOf_getD h₁ ht, List.mem_toFinset]
    exact hm
  have hpos := (p.nonempty_of_mem_parts hb).card_pos
  by_cases hcard : 1 < B.card
  · have hBH : B ∈ H := hH₁ ▸ (mem_topology_iff h₁ hn B).mpr ⟨t, ht, hm⟩
    let C : internalNodes H := ⟨B, mem_internalNodes.mpr ⟨hBH, hcard⟩⟩
    have hlt := current_rank_lt h₁ hn hH₁ f hc₁ C ht hm
    refine ⟨(f C).val + 1, by omega, ?_⟩
    rw [partitionsOf_getD h₂ (by omega), List.mem_toFinset]
    exact (hc₂ C).1
  · obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : B.card = 1)
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [partitionsOf_getD_zero, ha]
    exact mem_image.mpr ⟨a, mem_univ a, rfl⟩

private theorem history_eq_of_creation {n : ℕ} (h₁ h₂ : RankedHistory n) (hn : 0 < n)
    {H : Finset (Finset (Fin n))} (hH₁ : topology h₁ = H) (hH₂ : topology h₂ = H)
    (f : internalNodes H → Fin (Fintype.card (internalNodes H)))
    (hc₁ : ∀ B, B.val ∈ blocksAfter h₁ ((f B).val + 1) ∧
      B.val ∉ blocksAfter h₁ (f B).val)
    (hc₂ : ∀ B, B.val ∈ blocksAfter h₂ ((f B).val + 1) ∧
      B.val ∉ blocksAfter h₂ (f B).val) : h₁ = h₂ := by
  have hs : ∀ t < n, (partitionsOf h₁).getD t ∅ = (partitionsOf h₂).getD t ∅ := by
    intro t ht
    obtain ⟨p, hp⟩ := state_partition h₁ ht
    obtain ⟨q, hq⟩ := state_partition h₂ ht
    have hpq : p ≤ q := by
      intro B hb
      have hm : B ∈ blocksAfter h₁ t := by
        rw [← List.mem_toFinset, ← partitionsOf_getD h₁ ht, ← hp]
        exact hb
      obtain ⟨s, hst, hb'⟩ := appears_by h₁ h₂ hn hH₁ f hc₁ hc₂ ht hm
      obtain ⟨C, hc, hBC⟩ := state_coarsens h₂ hst ht hb'
      exact ⟨C, hq.symm ▸ hc, hBC⟩
    have hqp : q ≤ p := by
      intro B hb
      have hm : B ∈ blocksAfter h₂ t := by
        rw [← List.mem_toFinset, ← partitionsOf_getD h₂ ht, ← hq]
        exact hb
      obtain ⟨s, hst, hb'⟩ := appears_by h₂ h₁ hn hH₂ f hc₂ hc₁ ht hm
      obtain ⟨C, hc, hBC⟩ := state_coarsens h₁ hst ht hb'
      exact ⟨C, hp.symm ▸ hc, hBC⟩
    exact hp.symm.trans ((congrArg Finpartition.parts (le_antisymm hpq hqp)).trans hq)
  apply partitionsOf_injective
  refine List.ext_getElem (by simp [length_partitionsOf]) ?_
  intro t ht₁ ht₂
  have ht : t < n := by simpa only [length_partitionsOf] using ht₁
  simpa only [List.getD_eq_getElem _ _ ht₁, List.getD_eq_getElem _ _ ht₂] using hs t ht

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

private theorem binary_atMost_two {H : Finset (Finset (Fin n))}
    (hh : IsBinaryHierarchy univ H) : IsAtMostFurcating 2 H := by
  intro C hc
  obtain ⟨hcH, hcCard⟩ := mem_internalNodes.mp hc
  obtain ⟨X, hx, Y, hy, hd, hu⟩ := hh.2.2.2.2 C hcH hcCard
  have hnX := (hh.2.1 X hx).1
  have hnY := (hh.2.1 Y hy).1
  have hXlt : X.card < C.card := by
    have he := card_union_of_disjoint hd
    rw [hu] at he
    have := hnY.card_pos
    omega
  have hYlt : Y.card < C.card := by
    have he := card_union_of_disjoint hd
    rw [hu] at he
    have := hnX.card_pos
    omega
  have hXC : X ⊂ C := (ssubset_iff_subset_ne).mpr
    ⟨hu ▸ subset_union_left, fun he => by rw [he] at hXlt; omega⟩
  have hYC : Y ⊂ C := (ssubset_iff_subset_ne).mpr
    ⟨hu ▸ subset_union_right, fun he => by rw [he] at hYlt; omega⟩
  have hs : children H C ⊆ {X, Y} := by
    intro D hD
    obtain ⟨hDH, hDC, hmax⟩ := mem_children.mp hD
    have side : D ⊆ X ∨ D ⊆ Y := by
      rcases hh.2.2.2.1 D hDH X hx with hDX | hXD | hdX
      · exact Or.inl hDX
      · rcases hh.2.2.2.1 D hDH Y hy with hDY | hYD | hdY
        · exact Or.inr hDY
        · have hCD : C ⊆ D := hu ▸ union_subset hXD hYD
          exact (hDC.ne (Subset.antisymm hDC.subset hCD)).elim
        · left
          intro a ha
          have haC := hDC.subset ha
          rw [← hu, mem_union] at haC
          rcases haC with haX | haY
          · exact haX
          · exact (disjoint_left.mp hdY ha haY).elim
      · right
        intro a ha
        have haC := hDC.subset ha
        rw [← hu, mem_union] at haC
        rcases haC with haX | haY
        · exact (disjoint_left.mp hdX ha haX).elim
        · exact haY
    rcases side with hDX | hDY
    · simp only [mem_insert, mem_singleton]
      exact Or.inl (hmax X hx hXC hDX).symm
    · simp only [mem_insert, mem_singleton]
      exact Or.inr (hmax Y hy hYC hDY).symm
  exact (card_le_card hs).trans (by simpa using card_insert_le X ({Y} : Finset _))

private theorem topology_atMost_two (h : RankedHistory n) (hn : 0 < n) :
    IsAtMostFurcating 2 (topology h) := binary_atMost_two (topology_isBinaryHierarchy h hn)

private theorem total_binary_count {n : ℕ} (hn : 0 < n) :
    totalLabeledHistories 2 n = Fintype.card (RankedHistory n) := by
  rw [card_rankedHistory]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp [totalLabeledHistories_one]
    · have hn' : 0 < n := by omega
      have hn2 : 2 ≤ n + 1 := by omega
      rw [totalLabeledHistories_eq_sum 2 hn2, Nat.min_eq_right hn2, Icc_self,
        sum_singleton]
      have he : n + 1 + 1 - 2 = n := by omega
      rw [he, ih hn']
      rw [prod_Icc_succ_top (by omega)]
      exact mul_comm _ _

private theorem global_creation_bijection {n : ℕ} (hn : 0 < n) :
    ∃ F : RankedHistory n → Σ H : atMostFurcatingTopologies (Fin n) 2,
        ↥(labeledHistories H.val),
      Function.Bijective F ∧ ∀ h, (F h).1.val = topology h ∧ ∀ B,
        B.val ∈ blocksAfter h (((F h).2.val B).val + 1) ∧
          B.val ∉ blocksAfter h ((F h).2.val B).val := by
  classical
  choose f hc using fun h : RankedHistory n => creation_labeledHistory h hn
  have hm : ∀ h : RankedHistory n, topology h ∈ atMostFurcatingTopologies (Fin n) 2 := by
    intro h
    simp only [atMostFurcatingTopologies, mem_filter, mem_univ, true_and]
    exact ⟨Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy
        (topology_isBinaryHierarchy h hn), topology_atMost_two h hn⟩
  let F : RankedHistory n → Σ H : atMostFurcatingTopologies (Fin n) 2,
      ↥(labeledHistories H.val) := fun h => ⟨⟨topology h, hm h⟩, f h⟩
  have hf : ∀ h, (F h).1.val = topology h ∧ ∀ B,
      B.val ∈ blocksAfter h (((F h).2.val B).val + 1) ∧
        B.val ∉ blocksAfter h ((F h).2.val B).val := fun h => ⟨rfl, hc h⟩
  have hi : Function.Injective F := by
    intro h₁ h₂ he
    generalize hz₁ : F h₁ = z₁ at he
    generalize hz₂ : F h₂ = z₂ at he
    rcases z₁ with ⟨H₁, f₁⟩
    rcases z₂ with ⟨H₂, f₂⟩
    have hh₁ := hf h₁
    have hh₂ := hf h₂
    rw [hz₁] at hh₁
    rw [hz₂] at hh₂
    obtain ⟨hH, hF⟩ := Sigma.mk.inj_iff.mp he
    cases hH
    have hF' := eq_of_heq hF
    cases hF'
    exact history_eq_of_creation h₁ h₂ hn hh₁.1.symm hh₂.1.symm f₁.val hh₁.2 hh₂.2
  have hcard : Fintype.card (Σ H : atMostFurcatingTopologies (Fin n) 2,
      ↥(labeledHistories H.val)) = Fintype.card (RankedHistory n) := by
    rw [Fintype.card_sigma]
    have he := sum_coe_sort (atMostFurcatingTopologies (Fin n) 2)
      (fun H => #(labeledHistories H))
    calc
      _ = totalLabeledHistories 2 n := by
        simpa only [Fintype.card_coe, totalLabeledHistories] using he
      _ = _ := total_binary_count hn
  exact ⟨F, (Fintype.bijective_iff_injective_and_card F).mpr ⟨hi, hcard.symm⟩, hf⟩

/-- For `n ≥ 2` and `H = topology G`, the pair-merger histories whose clade set is `H`
correspond bijectively to the linear extensions of its nonsingleton clades under inclusion.
The extension assigns to each internal clade its zero-based merger index: a clade ranked `j`
is a block after `j+1` mergers but not after `j`. This is the representation bridge needed
by the binary specialization of the hierarchy count, not a second hook-length formula. -/
public theorem rankings_equiv_labeledHistories (G : RankedHistory n) (hn : 2 ≤ n) :
    ∃ e : ↥(rankings n (topology G)) ≃
        ↥(Coalescent.MultifurcatingHistories.labeledHistories (topology G)),
      ∀ h B, let j := ((e h).val B).val
             B.val ∈ blocksAfter h.val (j + 1) ∧ B.val ∉ blocksAfter h.val j
    := by
  classical
  have hn0 : 0 < n := by omega
  have hex : ∀ h : rankings n (topology G), ∃ f : ↥(labeledHistories (topology G)),
      ∀ B, B.val ∈ blocksAfter h.val ((f.val B).val + 1) ∧
        B.val ∉ blocksAfter h.val (f.val B).val := by
    rintro ⟨h, hh⟩
    have ht : topology h = topology G := (mem_filter.mp hh).2
    dsimp only
    rw [← ht]
    exact creation_labeledHistory h hn0
  choose f hc using hex
  have hi : Function.Injective f := by
    intro h₁ h₂ he
    apply Subtype.ext
    have hc₂ : ∀ B, B.val ∈ blocksAfter h₂.val (((f h₁).val B).val + 1) ∧
        B.val ∉ blocksAfter h₂.val ((f h₁).val B).val := by
      simpa only [← he] using hc h₂
    exact history_eq_of_creation h₁.val h₂.val hn0 (mem_filter.mp h₁.property).2
      (mem_filter.mp h₂.property).2 (f h₁).val (hc h₁) hc₂
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨F, hbij, hF⟩ := global_creation_bijection hn0
    have hHG : topology G ∈ atMostFurcatingTopologies (Fin n) 2 := by
      simp only [atMostFurcatingTopologies, mem_filter, mem_univ, true_and]
      exact ⟨Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy
        (topology_isBinaryHierarchy G hn0), topology_atMost_two G hn0⟩
    let H : atMostFurcatingTopologies (Fin n) 2 := ⟨topology G, hHG⟩
    obtain ⟨h, he⟩ := hbij.2 ⟨H, g⟩
    have hh := hF h
    rw [he] at hh
    have ht : topology h = topology G := hh.1.symm
    let r : rankings n (topology G) := ⟨h, by
      simp only [rankings, mem_filter, mem_univ, true_and]
      exact ht⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext
    funext B
    apply Fin.ext
    have hecard := internal_card G hn0
    have htf : (((f r).val B).val + 1) < n := by
      have := ((f r).val B).isLt
      omega
    have htg : ((g.val B).val + 1) < n := by
      have := (g.val B).isLt
      omega
    have hfg := current_rank_lt h hn0 ht (f r).val (hc r) B htg (hh.2 B).1
    have hgf := current_rank_lt h hn0 ht g.val hh.2 B htf (hc r B).1
    omega
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hc⟩

/-- For a binary hierarchy `H` on `n` leaves, the number of pair-merger histories
realizing `H`, times the product of `|B| - 1` over its nonsingleton clades `B`, is
`(n - 1)!`. In particular the clade set need not be given by a merger history. -/
theorem card_rankings_mul {H : Finset (Finset (Fin n))} (hh : IsBinaryHierarchy univ H) :
    (rankings n H).card * ∏ B ∈ H.filter (fun B => 1 < B.card), (B.card - 1) =
      (n - 1).factorial := by
  have hn : 0 < n := by simpa using (hh.2.1 _ hh.1).1.card_pos
  have hier := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy hh
  have hm : H ∈ atMostFurcatingTopologies (Fin n) 2 := by
    simp only [atMostFurcatingTopologies, mem_filter, mem_univ, true_and]
    exact ⟨hier, binary_atMost_two hh⟩
  have hpos : 0 < (labeledHistories H).card := by
    have hp := Nat.factorial_pos (internalNodes H).card
    rw [← card_labeledHistories_mul_prod hier] at hp
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hp
  obtain ⟨f, hf⟩ := card_pos.mp hpos
  obtain ⟨F, hbij, hF⟩ := global_creation_bijection hn
  obtain ⟨G, he⟩ := hbij.2 ⟨⟨H, hm⟩, ⟨f, hf⟩⟩
  have ht := (hF G).1
  rw [he] at ht
  change H = topology G at ht
  rw [ht]
  by_cases h : 2 ≤ n
  · obtain ⟨e, _⟩ := rankings_equiv_labeledHistories G h
    exact card_rankings_mul_of_equiv G h e
  · have : n = 1 := by omega
    subst n
    exact (by decide +kernel : ∀ g : RankedHistory 1, (rankings 1 (topology g)).card *
      ∏ B ∈ (topology g).filter (fun B => 1 < B.card), (B.card - 1) = (1 - 1).factorial) G

end Domains.Biology.PopulationGenetics.RankedGeneTree
