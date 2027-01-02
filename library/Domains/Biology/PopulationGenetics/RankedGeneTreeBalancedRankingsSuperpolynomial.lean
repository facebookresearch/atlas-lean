/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeCost
public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankedProbabilityRoot
public import Domains.Biology.PopulationGenetics.RankedGeneTreeBoundaryMassPosIff
public import Domains.Biology.PopulationGenetics.RankedGeneTreeIntervalMassEqSpectral
public import Domains.Biology.PopulationGenetics.RankedGeneTreeTotalRateStrictAnti


/-!
# Superpolynomial growth of balanced rankings

In a completely balanced binary topology, the two-leaf clades can be merged in any
order. The factorial lower bound from these orders proves that the number of rankings
eventually exceeds every fixed polynomial in the number of leaves.

Source: T. Stadler and J. H. Degnan, *A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree* (Remark 6).
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
  (cladesAlong mergeAlong_singletons)
open Finset

section Helpers

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
  (internalNodes mem_internalNodes subtreeInternalCount)

variable {n : ℕ}

private abbrev layer (G : RankedHistory n) (t : ℕ) := (partitionsOf G).getD t ∅

/-- The clades appearing up through partition `t`. -/
private def seen (G : RankedHistory n) (t : ℕ) : Finset (Finset (Fin n)) :=
  (range (t + 1)).biUnion (layer G)

private theorem layer_eq_blocks (G : RankedHistory n) {t : ℕ} (ht : t < n) :
    layer G t = (blocksAfter G t).toFinset := partitionsOf_getD G ht

private def leaves (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).image ({·})

private theorem layer_subset_seen (G : RankedHistory n) (t : ℕ) : layer G t ⊆ seen G t :=
  fun _ h => mem_biUnion.mpr ⟨t, mem_range.mpr (Nat.lt_succ_self t), h⟩

private theorem topology_eq_seen (G : RankedHistory n) (hn : 0 < n) :
    topology G = seen G (n - 1) := by
  rw [topology_eq_cladesAlong, cladesAlong, seen]
  apply biUnion_congr rfl
  intro t ht
  have ht' : t < n := by have := mem_range.mp ht; omega
  rw [mergeAlong_singletons, layer_eq_blocks G ht']

private theorem blocks_length (G : RankedHistory n) {t : ℕ} (ht : t ≤ n - 1) :
    (blocksAfter G t).length = n - t := by
  induction t with
  | zero => simp [blocksAfter]
  | succ t ih =>
    have ht' : t < n - 1 := by omega
    obtain ⟨_, hb, _⟩ := merge_indices G ht'
    rw [blocksAfter_step G t ht']
    simp only [mergeBlocks, List.length_eraseIdx, List.length_set, hb, ite_true]
    rw [ih ht'.le]
    omega

private theorem blocks_eq_of_prefix {G G' : RankedHistory n} {t : ℕ} (ht : t ≤ n - 1)
    (h : ∀ i : Fin (n - 1), i.val < t → G' i = G i) :
    blocksAfter G' t = blocksAfter G t := by
  induction t with
  | zero => simp [blocksAfter]
  | succ t ih =>
    have ht' : t < n - 1 := by omega
    rw [blocksAfter_step G' t ht', blocksAfter_step G t ht',
      ih ht'.le (fun i hi => h i (by omega)), h ⟨t, ht'⟩ (Nat.lt_succ_self t)]

private theorem mem_toFinset_merge (bs : List (Finset (Fin n))) (hnd : bs.Nodup)
    {a b : ℕ} (ha : a < bs.length) (hb : b < bs.length) (hab : a ≠ b)
    (C : Finset (Fin n)) :
    C ∈ (mergeBlocks bs a b).toFinset ↔
      C = bs[a] ∪ bs[b] ∨ (C ∈ bs ∧ C ≠ bs[a] ∧ C ≠ bs[b]) := by
  rw [List.mem_toFinset]
  simp only [mergeBlocks, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb, Option.getD_some]
  constructor
  · intro h
    obtain ⟨j, hj, hjb, hjC⟩ := List.mem_eraseIdx_iff_getElem.mp h
    rw [List.getElem_set] at hjC
    by_cases haj : a = j
    · exact Or.inl (by simpa [haj] using hjC.symm)
    · rw [ite_eq_right haj] at hjC
      refine Or.inr ⟨hjC ▸ List.getElem_mem _, ?_, ?_⟩
      · exact fun e => haj ((hnd.getElem_inj_iff.mp (hjC.trans e)).symm)
      · exact fun e => hjb (hnd.getElem_inj_iff.mp (hjC.trans e))
  · rintro (rfl | ⟨hC, hCa, hCb⟩)
    · exact List.mem_eraseIdx_iff_getElem.mpr
        ⟨a, by simpa using ha, hab, by simp⟩
    · obtain ⟨j, hj, hjC⟩ := List.mem_iff_getElem.mp hC
      have hja : a ≠ j := fun e => hCa (by simpa [e] using hjC.symm)
      have hjb : j ≠ b := fun e => hCb (by simpa [e] using hjC.symm)
      exact List.mem_eraseIdx_iff_getElem.mpr
        ⟨j, by simpa using hj, hjb, by simpa [List.getElem_set, hja] using hjC⟩

/-- Replace one merger by a prescribed pair of current blocks, keeping the earlier
partitions and their lineage labels. -/
private theorem exists_merge_at (G : RankedHistory n) {t : ℕ} (ht : t + 1 < n)
    (hnd : (blocksAfter G t).Nodup) {X Y : Finset (Fin n)}
    (hx : X ∈ layer G t) (hy : Y ∈ layer G t) (hne : X ≠ Y)
    (hfresh : X ∪ Y ∉ layer G t) :
    ∃ G' : RankedHistory n, (∀ u ≤ t, blocksAfter G' u = blocksAfter G u) ∧
      layer G' (t + 1) = insert (X ∪ Y) (((layer G t).erase X).erase Y) ∧
      (blocksAfter G' (t + 1)).Nodup := by
  have ht' : t < n - 1 := by omega
  let bs := blocksAfter G t
  have hl : bs.length = n - t := blocks_length G ht'.le
  rw [layer_eq_blocks G (by omega)] at hx hy hfresh
  obtain ⟨a, ha, haX⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  obtain ⟨b, hb, hbY⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
  change a < bs.length at ha
  change b < bs.length at hb
  change bs[a] = X at haX
  change bs[b] = Y at hbY
  have hab : a ≠ b := by rintro rfl; exact hne (haX.symm.trans hbY)
  let i : Fin (n - 1) := ⟨t, ht'⟩
  let j : Fin (n - i) := ⟨a, by simpa [i, hl] using ha⟩
  let k : Fin (n - i) := ⟨b, by simpa [i, hl] using hb⟩
  let G' := Function.update G i (⟨{j, k}, card_pair (fun e => hab (congrArg Fin.val e))⟩)
  have hprefix : ∀ u ≤ t, blocksAfter G' u = blocksAfter G u := by
    intro u hu
    apply blocks_eq_of_prefix (by omega)
    intro r hr
    have hri : r ≠ i := fun e => by subst r; simp [i] at hr; omega
    exact Function.update_of_ne hri _ _
  have hs : blocksAfter G' (t + 1) = mergeBlocks bs (min a b) (max a b) := by
    rw [blocksAfter_step G' t ht', hprefix t le_rfl]
    have he : (G' i).1.map Fin.valEmbedding = {a, b} := by
      simp [G', j, k]
    change mergeBlocks bs (((G' i).1.map Fin.valEmbedding).min.getD 0)
      (((G' i).1.map Fin.valEmbedding).max.getD 0) = _
    rw [he, Finset.min_insert, Finset.min_singleton, ← WithTop.coe_min,
      Finset.max_insert, Finset.max_singleton, ← WithBot.coe_max]
    rfl
  refine ⟨G', hprefix, ?_, ?_⟩
  · rw [layer_eq_blocks G' ht, layer_eq_blocks G (by omega), hs]
    change (mergeBlocks bs _ _).toFinset = insert _ ((bs.toFinset.erase X).erase Y)
    ext C
    simp only [mem_insert, mem_erase]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h, mem_toFinset_merge bs hnd ha hb hab, haX, hbY]
      simp only [List.mem_toFinset]
      tauto
    · rw [min_eq_right h, max_eq_left h, mem_toFinset_merge bs hnd hb ha hab.symm, haX, hbY,
        union_comm Y X]
      simp only [List.mem_toFinset]
      tauto
  · have hm : min a b < bs.length := lt_of_le_of_lt (min_le_left _ _) ha
    have hM : max a b < bs.length := max_lt ha hb
    have he : bs[min a b] ∪ bs[max a b] = X ∪ Y := by
      rcases le_total a b with h | h
      · simp only [min_eq_left h, max_eq_right h, haX, hbY]
      · simp only [min_eq_right h, max_eq_left h, haX, hbY, union_comm Y X]
    rw [hs]
    simp only [mergeBlocks, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
      List.getElem?_eq_getElem hM, Option.getD_some, he]
    exact (hnd.set (fun h => hfresh (List.mem_toFinset.mpr h))).eraseIdx _

/-- Two disjoint clades whose union is a clade are its maximal strict subclades. -/
private theorem eq_child_of_between {H : Finset (Finset (Fin n))}
    (hH : IsBinaryHierarchy univ H) {X Y D : Finset (Fin n)}
    (hx : X ∈ H) (hy : Y ∈ H) (hd : D ∈ H) (hxy : Disjoint X Y)
    (hxd : X ⊆ D) (hdu : D ⊆ X ∪ Y) (hne : D ≠ X ∪ Y) : D = X := by
  rcases hH.2.2.2.1 D hd Y hy with h | h | h
  · obtain ⟨a, ha⟩ := (hH.2.1 X hx).1
    exact (disjoint_left.mp hxy ha (h (hxd ha))).elim
  · exact (hne (Subset.antisymm hdu (union_subset hxd h))).elim
  · apply Subset.antisymm _ hxd
    intro a ha
    exact (mem_union.mp (hdu ha)).resolve_right (disjoint_left.mp h ha)

private theorem card_lt_union_of_disjoint {X Y : Finset (Fin n)}
    (hy : Y.Nonempty) (hd : Disjoint X Y) : X.card < (X ∪ Y).card := by
  rw [card_union_of_disjoint hd]
  exact Nat.lt_add_of_pos_right hy.card_pos

private def prefixClades (l : List (Finset (Fin n))) (t : ℕ) : Finset (Finset (Fin n)) :=
  leaves n ∪ (l.take t).toFinset

private theorem prefixClades_succ {l : List (Finset (Fin n))} {t : ℕ} (ht : t < l.length) :
    prefixClades l (t + 1) = insert l[t] (prefixClades l t) := by
  rw [prefixClades, List.take_add_one, List.getElem?_eq_getElem ht]
  ext C
  simp only [prefixClades, Option.toList_some, mem_union, mem_insert, List.mem_toFinset,
    List.mem_append, List.mem_singleton]
  tauto

private theorem next_not_mem_prefixClades {l : List (Finset (Fin n))} (hnd : l.Nodup)
    {t : ℕ} (ht : t < l.length) (hc : 1 < l[t].card) : l[t] ∉ prefixClades l t := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨a, _, ha⟩ := mem_image.mp h
    rw [← ha, card_singleton] at hc
    omega
  · obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp h)
    have hne : j ≠ t := by omega
    exact hne (hnd.getElem_inj_iff.mp he)

/-- Any list of the internal clades in increasing order of size can be realized as
a sequence of mergers. Each prefix records exactly the clades already formed. -/
private theorem realize_order {H : Finset (Finset (Fin n))} (hn : 0 < n)
    (hH : IsBinaryHierarchy univ H) {l : List (Finset (Fin n))}
    (hl : l.toFinset = internalNodes H) (hnd : l.Nodup)
    (hord : l.Pairwise fun X Y => X.card ≤ Y.card) (hlen : l.length = n - 1) :
    ∃ G : RankedHistory n, topology G = H ∧
      ∀ t ≤ l.length, seen G t = prefixClades l t := by
  have hlisted : ∀ {C}, C ∈ l ↔ C ∈ H ∧ 1 < C.card := fun {C} => by
    rw [← mem_internalNodes, ← hl, List.mem_toFinset]
  have hsH : leaves n ⊆ H := by
    intro C hC
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
    exact hH.2.2.1 a ha
  have hpH : ∀ t, prefixClades l t ⊆ H := by
    intro t C hC
    rcases mem_union.mp hC with hC | hC
    · exact hsH hC
    · exact (hlisted.mp (List.mem_of_mem_take (List.mem_toFinset.mp hC))).1
  have hstep : ∀ t ≤ l.length, ∃ G : RankedHistory n,
      (∀ u ≤ t, seen G u = prefixClades l u) ∧
      (∀ C ∈ seen G t, ∃ D ∈ layer G t, C ⊆ D) ∧ (blocksAfter G t).Nodup := by
    intro t ht
    induction t with
    | zero =>
      let G : RankedHistory n := fun i => Classical.choice (inferInstance :
        Nonempty (LineagePair (n - i)))
      have hinit : layer G 0 = leaves n := partitionsOf_getD_zero G
      have hzero : seen G 0 = leaves n := by
        simp only [seen, zero_add, range_one, singleton_biUnion, hinit]
      refine ⟨G, ?_, ?_, ?_⟩
      · intro u hu
        have : u = 0 := by omega
        subst u
        simpa [prefixClades] using hzero
      · intro C hC
        rw [hzero] at hC
        exact ⟨C, by rwa [hinit], Subset.rfl⟩
      · simpa [blocksAfter] using
          (List.nodup_finRange n).map (singleton_injective (α := Fin n))
    | succ t ih =>
      obtain ⟨G, hpast, hcover, hnodup⟩ := ih (by omega)
      have ht' : t < l.length := by omega
      let B := l[t]
      have ⟨hB, hBcard⟩ := hlisted.mp (List.getElem_mem ht')
      have hBnew : B ∉ seen G t := by
        rw [hpast t le_rfl]
        exact next_not_mem_prefixClades hnd ht' hBcard
      obtain ⟨X, hx, Y, hy, hd, hxy⟩ := hH.2.2.2.2 B hB hBcard
      have hseen : seen G t ⊆ H := hpast t le_rfl ▸ hpH t
      have hsmall : ∀ C ∈ H, C.card < B.card → C ∈ seen G t := by
        intro C hC hcard
        rw [hpast t le_rfl]
        by_cases hCi : 1 < C.card
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hlisted.mpr ⟨hC, hCi⟩)
          have hjt : j < t := by
            by_contra! h
            rcases h.eq_or_lt with rfl | h
            · exact (lt_irrefl _ hcard)
            · exact (not_le_of_gt hcard) (List.pairwise_iff_getElem.mp hord t j ht' hj h)
          exact mem_union_right _ (List.mem_toFinset.mpr
            (List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩))
        · have hpos := (hH.2.1 C hC).1.card_pos
          obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : C.card = 1)
          exact mem_union_left _ (mem_image.mpr ⟨a, mem_univ _, rfl⟩)
      have hsize : ∀ D ∈ seen G t, D.card ≤ B.card := by
        intro D hD
        rw [hpast t le_rfl] at hD
        rcases mem_union.mp hD with hD | hD
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hD
          simpa using hBcard.le
        · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hD)
          exact List.pairwise_iff_getElem.mp hord j t (by omega) ht' (by omega)
      have hcurrent : ∀ {U V}, U ∈ H → V ∈ H → Disjoint U V → U ∪ V = B → U ∈ layer G t := by
        intro U V hu hv huv he
        have hU := hsmall U hu (he ▸ card_lt_union_of_disjoint (hH.2.1 V hv).1 huv)
        obtain ⟨D, hD, hUD⟩ := hcover U hU
        have hDs := layer_subset_seen G t hD
        have hDB : D ⊆ B := by
          rcases hH.2.2.2.1 D (hseen hDs) B hB with h | h | h
          · exact h
          · exact (hBnew (eq_of_subset_of_card_le h (hsize D hDs) ▸ hDs)).elim
          · obtain ⟨a, ha⟩ := (hH.2.1 U hu).1
            exact (disjoint_left.mp h (hUD ha) (he ▸ mem_union_left V ha)).elim
        have heq := eq_child_of_between hH hu hv (hseen hDs) huv hUD
          (he.symm ▸ hDB) (fun e => hBnew (e.trans he ▸ hDs))
        exact heq ▸ hD
      have hxc := hcurrent hx hy hd hxy
      have hyc := hcurrent hy hx hd.symm ((union_comm Y X).trans hxy)
      have hne : X ≠ Y := by
        rintro rfl
        exact (hH.2.1 X hx).1.ne_empty (disjoint_self.mp hd)
      obtain ⟨G', hprev, hmerge, hnd'⟩ := exists_merge_at G (by omega) hnodup hxc hyc hne
        (fun h => hBnew (hxy ▸ layer_subset_seen G t h))
      have hs : ∀ u ≤ t, seen G' u = seen G u := by
        intro u hu
        apply biUnion_congr rfl
        intro v hv
        have hv' := mem_range.mp hv
        rw [layer_eq_blocks G' (by omega), layer_eq_blocks G (by omega), hprev v (by omega)]
      rw [hxy] at hmerge
      have hs' : seen G' (t + 1) = insert B (seen G t) := by
        rw [seen, range_add_one, biUnion_insert, hmerge]
        change _ ∪ seen G' t = _
        rw [hs t le_rfl]
        ext C
        have hm : C ∈ (layer G t).erase X → C ∈ seen G t := fun h =>
          layer_subset_seen G t (mem_of_mem_erase h)
        simp only [mem_union, mem_insert, mem_erase]
        aesop
      refine ⟨G', ?_, ?_, hnd'⟩
      · intro u hu
        rcases Nat.eq_or_lt_of_le hu with rfl | h
        · rw [hs', hpast t le_rfl, prefixClades_succ ht']
        · rw [hs u (by omega), hpast u (by omega)]
      · intro C hC
        rw [hs'] at hC
        rcases mem_insert.mp hC with rfl | hC
        · exact ⟨B, by rw [hmerge]; exact mem_insert_self .., Subset.rfl⟩
        · obtain ⟨D, hD, hCD⟩ := hcover C hC
          rw [hmerge]
          by_cases hDX : D = X
          · exact ⟨B, mem_insert_self .., hCD.trans (hxy ▸ hDX ▸ subset_union_left)⟩
          by_cases hDY : D = Y
          · exact ⟨B, mem_insert_self .., hCD.trans (hxy ▸ hDY ▸ subset_union_right)⟩
          exact ⟨D, mem_insert_of_mem (mem_erase.mpr ⟨hDY, mem_erase.mpr ⟨hDX, hD⟩⟩), hCD⟩
  obtain ⟨G, hG, _, _⟩ := hstep l.length le_rfl
  refine ⟨G, ?_, hG⟩
  rw [topology_eq_seen G hn, ← hlen, hG _ le_rfl, prefixClades, List.take_length, hl]
  apply Subset.antisymm
  · exact union_subset hsH (filter_subset _ _)
  · intro C hC
    by_cases hc : 1 < C.card
    · exact mem_union_right _ (mem_internalNodes.mpr ⟨hC, hc⟩)
    · have hpos := (hH.2.1 C hC).1.card_pos
      obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : C.card = 1)
      exact mem_union_left _ (mem_image.mpr ⟨a, mem_univ _, rfl⟩)

private def cherries (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.filter fun B => B.card = 2

/-- Equal leaf depths force every leaf to have a sibling that is also a leaf. -/
private theorem card_cherries {H : Finset (Finset (Fin n))} (hn : 2 ≤ n)
    (hH : IsBinaryHierarchy univ H) {k : ℕ}
    (hbal : ∀ a : Fin n, (H.filter fun B => a ∈ B ∧ 1 < B.card).card = k) :
    n = 2 * (cherries H).card := by
  have hcover : (cherries H).biUnion id = univ := by
    apply eq_univ_of_forall
    intro a
    let above := fun a : Fin n => H.filter fun B => a ∈ B ∧ 1 < B.card
    have hroot : (univ : Finset (Fin n)) ∈ above a := by
      exact mem_filter.mpr ⟨hH.1, mem_univ _, by simpa using (show 1 < n by omega)⟩
    have hne := (show (above a).Nonempty from ⟨univ, hroot⟩).image card
    obtain ⟨B, hBa, hmin⟩ := mem_image.mp (min'_mem _ hne)
    have hminimal : ∀ C ∈ above a, B.card ≤ C.card := fun C hC =>
      hmin.symm ▸ min'_le _ _ (mem_image.mpr ⟨C, hC, rfl⟩)
    obtain ⟨hB, haB, hBi⟩ := mem_filter.mp hBa
    obtain ⟨X, hx, Y, hy, hd, hxy⟩ := hH.2.2.2.2 B hB hBi
    have hpair : ∀ {U V}, U ∈ H → V ∈ H → Disjoint U V →
        U ∪ V = B → a ∈ U → B.card = 2 := by
      intro U V hu hv huv he ha
      have hU : U.card = 1 := by
        have hlt := card_lt_union_of_disjoint (hH.2.1 V hv).1 huv
        rw [he] at hlt
        have hpos := (hH.2.1 U hu).1.card_pos
        by_contra! h
        exact (not_le_of_gt hlt) (hminimal U (mem_filter.mpr ⟨hu, ha, by omega⟩))
      have hV : V.card = 1 := by
        have hpos := (hH.2.1 V hv).1.card_pos
        by_contra! h
        obtain ⟨b, hb⟩ := (hH.2.1 V hv).1
        have hsub : above a ⊆ above b := by
          intro C hC
          obtain ⟨hc, hac, hci⟩ := mem_filter.mp hC
          have hBC : B ⊆ C := by
            rcases hH.2.2.2.1 B hB C hc with h' | h' | h'
            · exact h'
            · exact (eq_of_subset_of_card_le h' (hminimal C hC)).symm.subset
            · exact (disjoint_left.mp h' haB hac).elim
          exact mem_filter.mpr ⟨hc, hBC (he ▸ mem_union_right U hb), hci⟩
        have heq := eq_of_subset_of_card_le hsub
          (show (above b).card ≤ (above a).card by rw [hbal b, hbal a])
        have hbV : V ∈ above b := mem_filter.mpr ⟨hv, hb, by omega⟩
        rw [← heq] at hbV
        exact disjoint_left.mp huv ha (mem_filter.mp hbV).2.1
      rw [← he, card_union_of_disjoint huv, hU, hV]
    have haXY : a ∈ X ∪ Y := hxy.symm ▸ haB
    have hc : B.card = 2 := (mem_union.mp haXY).elim
      (hpair hx hy hd hxy) (hpair hy hx hd.symm ((union_comm Y X).trans hxy))
    exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hc⟩, haB⟩
  have hdisj : (↑(cherries H) : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro X hx Y hy hne
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    rcases hH.2.2.2.1 X hx Y hy with h | h | h
    · exact (hne (eq_of_subset_of_card_le h (by omega))).elim
    · exact (hne (eq_of_subset_of_card_le h (by omega)).symm).elim
    · exact h
  have hsum := card_biUnion hdisj
  rw [hcover, card_univ, Fintype.card_fin] at hsum
  calc
    n = ∑ B ∈ cherries H, B.card := hsum
    _ = ∑ _ ∈ cherries H, 2 := sum_congr rfl fun B hB => (mem_filter.mp hB).2
    _ = 2 * (cherries H).card := by simp [mul_comm]

private theorem factorial_cherries_le_rankings (G : RankedHistory n) (hn : 0 < n) :
    (cherries (topology G)).card.factorial ≤ (rankings n (topology G)).card := by
  classical
  let H := topology G
  have hH := topology_isBinaryHierarchy G hn
  let C := cherries H
  let R := (internalNodes H).filter (fun B => 2 < B.card)
  have hpartition : C ∪ R = internalNodes H := by
    ext B
    simp only [C, R, cherries, internalNodes, mem_union, mem_filter]
    constructor
    · rintro (⟨h, hc⟩ | ⟨⟨h, hc⟩, _⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h, hc⟩
    · rintro ⟨h, hc⟩
      rcases eq_or_lt_of_le (show 2 ≤ B.card by omega) with he | hlt
      · exact Or.inl ⟨h, he.symm⟩
      · exact Or.inr ⟨⟨h, hc⟩, hlt⟩
  let rest := R.toList.mergeSort fun X Y => decide (X.card ≤ Y.card)
  have hperm : rest.Perm R.toList := List.mergeSort_perm ..
  have hrest : ∀ B, B ∈ rest ↔ B ∈ R := fun B => hperm.mem_iff.trans Finset.mem_toList
  let orders := C.toList.permutations.toFinset
  have hp : ∀ p ∈ orders, p.Perm C.toList := fun p h =>
    List.mem_permutations.mp (List.mem_toFinset.mp h)
  have hpC : ∀ p ∈ orders, ∀ B, B ∈ p ↔ B ∈ C :=
    fun p h _ => (hp p h).mem_iff.trans Finset.mem_toList
  have hreal : ∀ p : orders, ∃ G' : RankedHistory n, topology G' = H ∧
      ∀ t ≤ p.val.length, seen G' t = prefixClades p.val t := by
    intro p
    let l := p.val ++ rest
    have hl : l.toFinset = internalNodes H := by
      rw [← hpartition]
      ext B
      simp only [l, List.toFinset_append, mem_union, List.mem_toFinset, hpC _ p.property, hrest]
    have hnd : l.Nodup := by
      refine List.nodup_append.mpr ⟨(hp _ p.property).nodup_iff.mpr (nodup_toList _),
        hperm.nodup_iff.mpr (nodup_toList _), ?_⟩
      intro B hB D hD he
      subst D
      have htwo : B.card = 2 := (mem_filter.mp ((hpC _ p.property _).mp hB)).2
      have hmore : 2 < B.card := (mem_filter.mp ((hrest _).mp hD)).2
      omega
    have hord : l.Pairwise fun X Y => X.card ≤ Y.card := by
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj _
        have hc : ∀ B ∈ p.val, B.card = 2 := fun B h =>
          (mem_filter.mp ((hpC _ p.property B).mp h)).2
        rw [hc _ (List.getElem_mem hi), hc _ (List.getElem_mem hj)]
      · exact (List.pairwise_mergeSort
          (le := fun X Y : Finset (Fin n) => decide (X.card ≤ Y.card))
          (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
          (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
          R.toList).imp (fun h => of_decide_eq_true h)
      · intro X hx Y hy
        have hX : X.card = 2 := (mem_filter.mp ((hpC _ p.property _).mp hx)).2
        have hY : 2 < Y.card := (mem_filter.mp ((hrest _).mp hy)).2
        omega
    have hlen : l.length = n - 1 := by
      have hcount := topology_subtreeInternalCount G hn hH.1
      simp [subtreeInternalCount] at hcount
      rwa [← List.toFinset_card_of_nodup hnd, hl]
    obtain ⟨G', he, hs⟩ := realize_order hn hH hl hnd hord hlen
    refine ⟨G', he, fun t ht => ?_⟩
    rw [hs t (by simp [l]; omega), prefixClades, prefixClades, List.take_append_of_le_length ht]
  choose f htop hseen using hreal
  let F : orders → ↥(rankings n H) := fun p =>
    ⟨f p, mem_filter.mpr ⟨mem_univ _, htop p⟩⟩
  have hinj : Function.Injective F := by
    intro p q he
    apply Subtype.ext
    have hf : f p = f q := congrArg Subtype.val he
    have hpLen := (hp _ p.property).length_eq
    have hqLen := (hp _ q.property).length_eq
    have hEq : ∀ t ≤ p.val.length, prefixClades p.val t = prefixClades q.val t := by
      intro t ht
      rw [← hseen p t ht, ← hseen q t (by omega), hf]
    apply List.ext_getElem (hpLen.trans hqLen.symm)
    intro i hi hj
    have hc : 1 < p.val[i].card := by
      have htwo : p.val[i].card = 2 :=
        (mem_filter.mp ((hpC _ p.property _).mp (List.getElem_mem hi))).2
      omega
    have hnew := next_not_mem_prefixClades ((hp _ p.property).nodup_iff.mpr (nodup_toList _))
      hi hc
    have hs := hEq (i + 1) (by omega)
    rw [prefixClades_succ hi, prefixClades_succ hj, ← hEq i (by omega)] at hs
    have hmem : p.val[i] ∈ insert q.val[i] (prefixClades p.val i) :=
      hs ▸ mem_insert_self ..
    exact (mem_insert.mp hmem).resolve_right hnew
  have hle := Fintype.card_le_of_injective F hinj
  simpa [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ (nodup_toList _)),
    List.length_permutations] using hle

private theorem polynomial_lt_factorial {A d m : ℕ} (hm : A * 4 ^ d + 2 * d + 2 ≤ m) :
    A * (2 * m) ^ d < m.factorial := by
  have hx : A * 4 ^ d < m - d := by omega
  calc
    A * (2 * m) ^ d ≤ A * (4 * (m - d)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (A * 4 ^ d) * (m - d) ^ d := by rw [mul_pow, mul_assoc]
    _ < (m - d) ^ (d + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hx (pow_pos (by omega) _)
    _ ≤ m.descFactorial (d + 1) := by
      have h := Nat.pow_sub_le_descFactorial m (d + 1)
      rwa [show m + 1 - (d + 1) = m - d by omega] at h
    _ ≤ m.factorial := by
      rw [Nat.descFactorial_eq_div (by omega)]
      exact Nat.div_le_self _ _

end Helpers

/-- Remark 6: for completely balanced binary topologies on `2^k` leaves, the number of
rankings eventually exceeds every fixed polynomial bound. Perfect balance is expressed by
every labeled leaf lying under exactly `k` internal clades. This is not a lower bound on
all possible algorithms for unranked probability. -/
public theorem balanced_rankings_superpolynomial (A d : ℕ) : ∃ k₀, ∀ k ≥ k₀,
    ∀ G : RankedHistory (2 ^ k), (∀ a : Fin (2 ^ k),
      ((topology G).filter fun B => a ∈ B ∧ 1 < B.card).card = k) →
    A * (2 ^ k) ^ d < (rankings (2 ^ k) (topology G)).card
    := by
  refine ⟨A * 4 ^ d + 2 * d + 2, ?_⟩
  intro k hk G hbal
  have hn : 2 ≤ (2 : ℕ) ^ k := by
    simpa using (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega))
  have hcount := card_cherries hn (topology_isBinaryHierarchy G (by omega)) hbal
  let m := (cherries (topology G)).card
  change 2 ^ k = 2 * m at hcount
  have hpow : 2 ^ k = 2 * (2 : ℕ) ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by rw [show k - 1 + 1 = k by omega]
      _ = _ := pow_succ' _ _
  have hm : A * 4 ^ d + 2 * d + 2 ≤ m := by
    have he : m = 2 ^ (k - 1) := by omega
    rw [he]
    have := Nat.lt_two_pow_self (n := k - 1)
    omega
  calc
    A * (2 ^ k) ^ d = A * (2 * m) ^ d := congrArg (fun x : ℕ => A * x ^ d) hcount
    _ < m.factorial := polynomial_lt_factorial hm
    _ ≤ (rankings (2 ^ k) (topology G)).card := factorial_cherries_le_rankings G (by omega)

end Domains.Biology.PopulationGenetics.RankedGeneTree
