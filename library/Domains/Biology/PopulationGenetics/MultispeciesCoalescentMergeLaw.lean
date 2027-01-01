/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The clusters formed in a population of the multispecies coalescent

In the multispecies coalescent the lineages leaving two sister populations enter their common
ancestral population, where pairs of lineages merge in random order. This file gives the
probability that the clusters formed so far, that is the sets of sampled genes below the lineages
seen up to a stage, are exactly a given family `A`: after `s` mergers in the ancestral population,
and at the top of its branch. It relates the values for `s + 1` mergers to those for `s` mergers and
smaller families, so that these probabilities can be computed population by population.

## Main definitions

* `clusterLaw T A`: the probability that the clusters formed in the populations of `T`, up to the
  top of its root branch, are the family `A`.
* `mergeLaw l r s A`: the probability that, after `s` mergers in the population above `l` and `r`,
  the clusters formed so far are the family `A`.

## Main results

* `mergeLaw_zero`: before the first merger the two sister populations are independent.
* `mergeLaw_succ`: a recursion on the number of mergers, by the cluster that the last one makes.
* `clusterLaw_node`: the law at the top of a branch, by the number of mergers in the branch.
* `geneTreeProb_node`: the probability of a gene tree, by the number of mergers in the root
  population.

## Conventions

`SpeciesTree.DistinctLeaves T` says that no species labels two leaves of `T`, and `IsTreeFamily A`
that the sets of `A` are nonempty and pairwise nested or disjoint and that each of them with two or
more elements is a disjoint union of two sets of `A`. The probabilities are given by the formulas of
`exitLaw` and `geneTreeProb` for all real branch lengths; they are probabilities when the branch
lengths are nonnegative. A family with `k` sets, formed from genes sampled in `m` species, leaves
`2 m - k` lineages.
-/

@[expose] public section

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting

namespace MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

variable {n : ℕ}

/-! ### One merger -/

-- The lineages after the merger of the pair `q` of the lineages `bs`.
private abbrev mergePair {m : ℕ} (q : LineagePair m) (bs : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  mergeBlocks bs (pairLo q) (pairHi q)

-- The lineage made by the merger of the pair `q` of the lineages `bs`.
private abbrev newBlock {m : ℕ} (q : LineagePair m) (bs : List (Finset (Fin n))) :
    Finset (Fin n) :=
  bs.getD (pairLo q) ∅ ∪ bs.getD (pairHi q) ∅

private theorem newBlock_eq {m : ℕ} (q : LineagePair m) {bs : List (Finset (Fin n))}
    (hlo : pairLo q < bs.length) (hhi : pairHi q < bs.length) :
    newBlock q bs = bs[pairLo q] ∪ bs[pairHi q] := by
  rw [newBlock, List.getD_eq_getElem _ _ hlo, List.getD_eq_getElem _ _ hhi]

-- A merger replaces two of the lineages by their union.
private theorem mergePair_perm {m : ℕ} (q : LineagePair m) {bs : List (Finset (Fin n))}
    (hlo : pairLo q < bs.length) (hhi : pairHi q < bs.length) : ∃ R,
      bs.Perm (bs[pairLo q] :: bs[pairHi q] :: R) ∧ (mergePair q bs).Perm (newBlock q bs :: R) := by
  have hab := (pairLo_lt_pairHi q).1
  have hae : pairLo q < (bs.eraseIdx (pairHi q)).length := by
    rw [List.length_eraseIdx_of_lt hhi]; omega
  refine ⟨(bs.eraseIdx (pairHi q)).eraseIdx (pairLo q), ?_, ?_⟩
  · have ea : (bs.eraseIdx (pairHi q))[pairLo q] = bs[pairLo q] := by
      simp [List.getElem_eraseIdx, hab]
    refine ((List.getElem_cons_eraseIdx_perm hhi).symm.trans (List.Perm.cons _
      (List.getElem_cons_eraseIdx_perm hae).symm)).trans ?_
    rw [ea]
    exact List.Perm.swap _ _ _
  · rw [mergePair, mergeBlocks, List.eraseIdx_set_gt hab]
    exact List.set_perm_cons_eraseIdx hae _

/-! ### Lineages and clusters of a partial genealogy -/

-- The `m` lineages `bs` and the clusters `acc` of a genealogy of the genes `z` that is not yet
-- complete: the lineages are disjoint clusters, each cluster is below a lineage, and each cluster
-- with two or more genes arose from the merger of two clusters.
private structure Lineages (z : Finset (Fin n)) (m : ℕ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n))) : Prop where
  length : bs.length = m
  pos : 1 ≤ m
  disj : bs.Pairwise Disjoint
  current : ∀ B ∈ bs, B ∈ acc
  nonempty : ∀ B ∈ acc, B.Nonempty
  subset : ∀ B ∈ acc, B ⊆ z
  cover : ∀ B ∈ acc, ∃ X ∈ bs, B ⊆ X
  split : ∀ B ∈ acc, 1 < #B → ∃ X ∈ acc, ∃ Y ∈ acc, Disjoint X Y ∧ X ∪ Y = B
  card : #acc + m = 2 * #z

variable {z : Finset (Fin n)} {m : ℕ} {bs : List (Finset (Fin n))} {acc : Finset (Finset (Fin n))}

-- Different lineages are disjoint.
private theorem Lineages.eq_of_not_disjoint (h : Lineages z m bs acc) {x y : ℕ}
    (hx : x < bs.length) (hy : y < bs.length) (hd : ¬ Disjoint bs[x] bs[y]) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hlt
  · exact absurd (List.pairwise_iff_getElem.1 h.disj x y hx hy hlt) hd
  · exact heq
  · exact absurd (List.pairwise_iff_getElem.1 h.disj y x hy hx hlt).symm hd

private theorem Lineages.merge (h : Lineages z m bs acc) (q : LineagePair m) :
    Lineages z (m - 1) (mergePair q bs) (insert (newBlock q bs) acc) ∧ newBlock q bs ∉ acc ∧
      insert (newBlock q bs) acc = acc ∪ (mergePair q bs).toFinset := by
  have hm := h.length
  obtain ⟨hab, hhi⟩ := pairLo_lt_pairHi q
  replace hhi := hhi.trans_eq hm.symm
  have hlo := hab.trans hhi
  obtain ⟨R, hold, hperm⟩ := mergePair_perm q hlo hhi
  have hnew := newBlock_eq q hlo hhi
  have hsymm : Std.Symm (α := Finset (Fin n)) Disjoint := ⟨fun _ _ h => h.symm⟩
  have hd := (hold.pairwise_iff fun h => h.symm).1 h.disj
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd
  obtain ⟨⟨hXY, hXR⟩, hYR, hR⟩ := hd
  have hX : bs[pairLo q] ∈ acc := h.current _ (List.getElem_mem hlo)
  have hY : bs[pairHi q] ∈ acc := h.current _ (List.getElem_mem hhi)
  have hRacc : ∀ B ∈ R, B ∈ acc := fun B hB => h.current _ (hold.symm.subset (by simp [hB]))
  rw [hnew] at hperm ⊢
  set X := bs[pairLo q]
  set Y := bs[pairHi q]
  have hnot : X ∪ Y ∉ acc := fun hc => by
    obtain ⟨a, ha⟩ := h.nonempty X hX
    obtain ⟨b, hb⟩ := h.nonempty Y hY
    obtain ⟨Z, hZ, hsub⟩ := h.cover _ hc
    have haZ := hsub (mem_union_left _ ha)
    have hbZ := hsub (mem_union_right _ hb)
    rcases List.mem_cons.1 (hold.subset hZ) with rfl | hZ
    · exact disjoint_left.1 hXY hbZ hb
    rcases List.mem_cons.1 hZ with rfl | hZ
    · exact disjoint_left.1 hXY ha haZ
    · exact disjoint_left.1 (hXR Z hZ) ha haZ
  have hlen := hold.length_eq
  have hlen' := hperm.length_eq
  simp only [List.length_cons] at hlen hlen'
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnot, ?_⟩
  · refine (hperm.pairwise_iff fun h => h.symm).2 (List.Pairwise.cons (fun B hB => ?_) hR)
    exact disjoint_union_left.2 ⟨hXR B hB, hYR B hB⟩
  · intro B hB
    rcases List.mem_cons.1 (hperm.subset hB) with rfl | hB
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hRacc B hB)
  · intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact (h.nonempty X hX).mono subset_union_left
    · exact h.nonempty B hB
  · intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact union_subset (h.subset X hX) (h.subset Y hY)
    · exact h.subset B hB
  · intro B hB
    have hU : X ∪ Y ∈ mergePair q bs := hperm.symm.subset (by simp)
    rcases mem_insert.1 hB with rfl | hB
    · exact ⟨_, hU, Subset.rfl⟩
    obtain ⟨Z, hZ, hsub⟩ := h.cover B hB
    rcases List.mem_cons.1 (hold.subset hZ) with rfl | hZ
    · exact ⟨_, hU, hsub.trans subset_union_left⟩
    rcases List.mem_cons.1 hZ with rfl | hZ
    · exact ⟨_, hU, hsub.trans subset_union_right⟩
    · exact ⟨Z, hperm.symm.subset (by simp [hZ]), hsub⟩
  · intro B hB hc
    rcases mem_insert.1 hB with rfl | hB
    · exact ⟨X, mem_insert_of_mem hX, Y, mem_insert_of_mem hY, hXY, rfl⟩
    · obtain ⟨X', hX', Y', hY', h1, h2⟩ := h.split B hB hc
      exact ⟨X', mem_insert_of_mem hX', Y', mem_insert_of_mem hY', h1, h2⟩
  · rw [card_insert_of_notMem hnot]
    have := h.card
    omega
  · ext B
    simp only [mem_insert, mem_union, List.mem_toFinset, hperm.mem_iff, List.mem_cons]
    constructor
    · rintro (rfl | hB)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hB
    · rintro (hB | rfl | hB)
      · exact Or.inr hB
      · exact Or.inl rfl
      · exact Or.inr (hRacc B hB)

/-! ### Histories of mergers -/

private theorem mergeAlong_zero' (h : RankedHistory m) : mergeAlong bs h 0 = bs := by
  simp [mergeAlong]

private theorem mergeAlong_succ' (h : RankedHistory m) {t : ℕ} (ht : t < m - 1) :
    mergeAlong bs h (t + 1) = mergePair (h ⟨t, ht⟩) (mergeAlong bs h t) := by
  have htake : (List.finRange (m - 1)).take (t + 1) =
      (List.finRange (m - 1)).take t ++ [⟨t, ht⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using ht), List.getElem_finRange]
    rfl
  rw [mergeAlong, htake, List.foldl_append]
  rfl

private theorem cladesAlong_zero' (h : RankedHistory m) :
    cladesAlong bs h 0 = bs.toFinset := by
  simp [cladesAlong, mergeAlong_zero']

private theorem cladesAlong_succ' (h : RankedHistory m) (t : ℕ) :
    cladesAlong bs h (t + 1) = cladesAlong bs h t ∪ (mergeAlong bs h (t + 1)).toFinset := by
  rw [cladesAlong, range_add_one, biUnion_insert, union_comm]
  rfl

-- The lineages and clusters after `t` mergers.
private theorem Lineages.along (hg : Lineages z m bs acc) (h : RankedHistory m) {t : ℕ}
    (ht : t < m) : Lineages z (m - t) (mergeAlong bs h t) (acc ∪ cladesAlong bs h t) := by
  induction t with
  | zero =>
    rw [mergeAlong_zero', cladesAlong_zero', union_eq_left.2 fun B hB =>
      hg.current B (List.mem_toFinset.1 hB)]
    exact hg
  | succ t ih =>
    have ih := ih (by omega)
    obtain ⟨h1, -, h2⟩ := ih.merge (h ⟨t, by omega⟩)
    rw [mergeAlong_succ' h (by omega), cladesAlong_succ', ← union_assoc,
      mergeAlong_succ' h (by omega), ← h2]
    exact h1

private theorem mergeAlong_congr {h h' : RankedHistory m} {t : ℕ}
    (he : ∀ i : Fin (m - 1), (i : ℕ) < t → h i = h' i) :
    mergeAlong bs h t = mergeAlong bs h' t := by
  rw [mergeAlong, mergeAlong]
  refine List.foldl_ext _ _ _ fun L i hi => ?_
  rw [he i]
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hi
  simp only [List.getElem_finRange, Fin.val_cast]
  omega

private theorem cladesAlong_congr {h h' : RankedHistory m} {t : ℕ}
    (he : ∀ i : Fin (m - 1), (i : ℕ) < t → h i = h' i) :
    cladesAlong bs h t = cladesAlong bs h' t := by
  refine biUnion_congr rfl fun u hu => ?_
  rw [mergeAlong_congr fun i hi => he i (hi.trans_le (Nat.lt_succ_iff.1 (mem_range.1 hu)))]

/-! ### The last merger -/

-- Tree family. A family `A` of sets of sampled genes is a tree family if its sets are nonempty, any
-- two of them are nested or disjoint, and each of its sets with two or more elements is the union
-- of two disjoint sets of `A`.
structure IsTreeFamily (A : Finset (Finset (Fin n))) : Prop where
  /-- The sets of the family are nonempty. -/
  nonempty : ∀ B ∈ A, B.Nonempty
  /-- Two sets of the family are nested or disjoint. -/
  nested : ∀ B ∈ A, ∀ D ∈ A, B ⊆ D ∨ D ⊆ B ∨ Disjoint B D
  /-- A set with two or more elements is the union of two disjoint sets of the family. -/
  split : ∀ B ∈ A, 1 < #B → ∃ X ∈ A, ∃ Y ∈ A, Disjoint X Y ∧ X ∪ Y = B

variable {A : Finset (Finset (Fin n))} {c : Finset (Fin n)}

-- In a family without the cluster `c`, no cluster contains `c`.
private theorem Lineages.not_subset (hg : Lineages z m bs (A.erase c)) (hA : IsTreeFamily A)
    (hc : c ∈ A) (hc1 : 1 < #c) : ∀ Z ∈ A.erase c, ¬ c ⊆ Z := by
  suffices ∀ k, ∀ Z ∈ A.erase c, #Z = k → ¬ c ⊆ Z from fun Z hZ => this _ Z hZ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro Z hZ rfl hcZ
    obtain ⟨X, hX, Y, hY, hd, hu⟩ := hg.split Z hZ (hc1.trans_le (card_le_card hcZ))
    have hXc := mem_erase.1 hX
    have hYc := mem_erase.1 hY
    have hcard := card_union_of_disjoint hd
    rw [hu] at hcard
    have hXpos := (hA.nonempty X hXc.2).card_pos
    have hYpos := (hA.nonempty Y hYc.2).card_pos
    have side : ∀ {P Q : Finset (Fin n)}, P ∪ Q = Z → Disjoint c P → c ⊆ Q :=
      fun hPQ hdis a ha => by
        have := hcZ ha
        rw [← hPQ, mem_union] at this
        exact this.resolve_left (disjoint_left.1 hdis ha)
    rcases hA.nested c hc X hXc.2 with h | h | h
    · exact ih _ (by omega) X hX rfl h
    · rcases hA.nested c hc Y hYc.2 with h' | h' | h'
      · exact ih _ (by omega) Y hY rfl h'
      · exact (mem_erase.1 hZ).1 (Subset.antisymm (hu ▸ union_subset h h') hcZ)
      · exact hXc.1 (Subset.antisymm h (side (by rw [union_comm]; exact hu) h'))
    · exact ih _ (by omega) Y hY rfl (side hu h)

-- The two halves of the missing cluster are lineages.
private theorem Lineages.mem_of_split (hg : Lineages z m bs (A.erase c)) (hA : IsTreeFamily A)
    (hc : c ∈ A) (hc1 : 1 < #c) {X Y : Finset (Fin n)} (hX : X ∈ A) (hY : Y ∈ A) (hd : Disjoint X Y)
    (hu : X ∪ Y = c) : X ∈ bs := by
  obtain ⟨a, ha⟩ := hA.nonempty X hX
  obtain ⟨b, hb⟩ := hA.nonempty Y hY
  have hXc : X ≠ c := fun e => disjoint_left.1 hd (e ▸ hu ▸ mem_union_right _ hb) hb
  obtain ⟨Z, hZ, hXZ⟩ := hg.cover X (mem_erase.2 ⟨hXc, hX⟩)
  have hZ' := hg.current Z hZ
  obtain ⟨hZc, hZA⟩ := mem_erase.1 hZ'
  have hac : a ∈ c := hu ▸ mem_union_left _ ha
  rcases hA.nested Z hZA c hc with h | h | h
  · rcases hA.nested Z hZA Y hY with h' | h' | h'
    · exact absurd (h' (hXZ ha)) (disjoint_left.1 hd ha)
    · exact absurd (Subset.antisymm h (hu ▸ union_subset hXZ h')) hZc
    · have : Z ⊆ X := fun x hx => by
        have := h hx
        rw [← hu, mem_union] at this
        exact this.resolve_right (disjoint_left.1 h' hx)
      rwa [Subset.antisymm hXZ this]
  · exact absurd h (hg.not_subset hA hc hc1 Z hZ')
  · exact absurd hac (disjoint_left.1 h (hXZ ha))

private theorem Lineages.one_lt_card_newBlock (hg : Lineages z m bs acc) (q : LineagePair m) :
    1 < #(newBlock q bs) := by
  obtain ⟨hab, hhi⟩ := pairLo_lt_pairHi q
  replace hhi := hhi.trans_eq hg.length.symm
  have hlo := hab.trans hhi
  rw [newBlock_eq q hlo hhi,
    card_union_of_disjoint (List.pairwise_iff_getElem.1 hg.disj _ _ hlo hhi hab)]
  have h1 := (hg.nonempty _ (hg.current _ (List.getElem_mem hlo))).card_pos
  have h2 := (hg.nonempty _ (hg.current _ (List.getElem_mem hhi))).card_pos
  omega

-- The pairs whose merger completes the family `A` correspond to the possible last clusters of `A`.
private theorem Lineages.sum_pairs (hg : Lineages z m bs acc) (hA : IsTreeFamily A) :
    ∑ q : LineagePair m, (if insert (newBlock q bs) acc = A then (1 : ℝ) else 0) =
      ∑ c ∈ A with 1 < #c, if acc = A.erase c then 1 else 0 := by
  have hm := hg.length
  rw [sum_boole, sum_boole]
  congr 1
  refine card_bij (fun q _ => newBlock q bs) (fun q hq => ?_) (fun q _ q' _ he => ?_) fun c hc => ?_
  · have hq := (mem_filter.1 hq).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨hq ▸ mem_insert_self _ _, hg.one_lt_card_newBlock q⟩, ?_⟩
    rw [← hq, erase_insert (hg.merge q).2.1]
  · obtain ⟨hab, hhi⟩ := pairLo_lt_pairHi q
    obtain ⟨hab', hhi'⟩ := pairLo_lt_pairHi q'
    replace hhi := hhi.trans_eq hm.symm
    replace hhi' := hhi'.trans_eq hm.symm
    rw [newBlock_eq q (hab.trans hhi) hhi, newBlock_eq q' (hab'.trans hhi') hhi'] at he
    have key : ∀ w (hw : w < bs.length), bs[w] ⊆ bs[pairLo q] ∪ bs[pairHi q] →
        w = pairLo q' ∨ w = pairHi q' := fun w hw hsub => by
      obtain ⟨a, ha⟩ := hg.nonempty _ (hg.current _ (List.getElem_mem hw))
      have := hsub ha
      rw [he, mem_union] at this
      exact this.imp (fun h => hg.eq_of_not_disjoint hw _ fun hd => disjoint_left.1 hd ha h)
        fun h => hg.eq_of_not_disjoint hw _ fun hd => disjoint_left.1 hd ha h
    have h1 := key _ (hab.trans hhi) subset_union_left
    have h2 := key _ hhi subset_union_right
    obtain ⟨a, b, _, _, _, hq, hlo₁, hhi₁⟩ := pairLo_pairHi_spec q
    obtain ⟨a', b', _, _, _, hq', hlo₂, hhi₂⟩ := pairLo_pairHi_spec q'
    refine Subtype.ext (map_injective Fin.valEmbedding ?_)
    rw [hq, hq']
    ext w
    simp only [mem_insert, mem_singleton]
    omega
  · obtain ⟨hc', rfl⟩ := mem_filter.1 hc
    obtain ⟨hcA, hc1⟩ := mem_filter.1 hc'
    obtain ⟨X, hX, Y, hY, hd, hu⟩ := hA.split c hcA hc1
    obtain ⟨x, hx, hxX⟩ := List.getElem_of_mem (hg.mem_of_split hA hcA hc1 hX hY hd hu)
    obtain ⟨y, hy, hyY⟩ := List.getElem_of_mem (hg.mem_of_split hA hcA hc1 hY hX hd.symm
      (by rw [union_comm]; exact hu))
    have hxy : (⟨x, by omega⟩ : Fin m) ≠ ⟨y, by omega⟩ := fun e => by
      obtain rfl : x = y := congrArg Fin.val e
      obtain ⟨a, ha⟩ := hA.nonempty X hX
      exact disjoint_left.1 hd ha (by rw [← hyY, hxX]; exact ha)
    let q : LineagePair m := ⟨{⟨x, by omega⟩, ⟨y, by omega⟩}, card_pair hxy⟩
    have hnew : newBlock q bs = c := by
      obtain ⟨hlo, hhi⟩ := pairLo_pairHi_of_map q (u := x) (v := y) (by simp [q])
      rw [newBlock, hlo, hhi, ← hu, ← hxX, ← hyY]
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy]
      · rw [min_eq_right h, max_eq_left h, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy,
          union_comm]
    exact ⟨q, mem_filter.2 ⟨mem_univ _, by rw [hnew, insert_erase hcA]⟩, hnew⟩

-- Clusters after a number of mergers. Start with `m` lineages, given by the list `bs` of their sets
-- of sampled genes, and with the family `acc` of the clusters formed earlier, and let the lineages
-- merge by random joining. This is the probability that `s < m` and that the clusters after the
-- first `s` mergers, those of `acc` together with all lineages present up to then, are exactly the
-- family `A`.
private noncomputable def lawAfterMergers (m : ℕ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n))) (s : ℕ) (A : Finset (Finset (Fin n))) : ℝ :=
  ∫ h, (if s < m ∧ acc ∪ cladesAlong bs h s = A then 1 else 0) ∂randomJoining m

private theorem Lineages.after_zero (hg : Lineages z m bs acc) (A : Finset (Finset (Fin n))) :
    lawAfterMergers m bs acc 0 A = if acc = A then 1 else 0 := by
  have h : acc ∪ bs.toFinset = acc := union_eq_left.2 fun B hB =>
    hg.current B (List.mem_toFinset.1 hB)
  simp only [lawAfterMergers, cladesAlong_zero', h, hg.pos, Nat.lt_of_lt_of_le Nat.zero_lt_one,
    true_and]
  rw [integral_const, probReal_univ, one_smul]

-- Each merger makes one new cluster.
private theorem Lineages.after_eq_zero (hg : Lineages z m bs acc) {s : ℕ} (hs : #acc + s ≠ #A) :
    lawAfterMergers m bs acc s A = 0 := by
  rw [lawAfterMergers, integral_eq_zero_of_ae]
  refine Filter.Eventually.of_forall fun h => ite_eq_right fun ⟨h1, h2⟩ => hs ?_
  have h3 := (hg.along h h1).card
  have h4 := hg.card
  rw [h2] at h3
  omega

-- At least one lineage is left.
private theorem Lineages.after_eq_zero' (hg : Lineages z m bs acc) (hA : 2 * #z ≤ #A) (s : ℕ) :
    lawAfterMergers m bs acc s A = 0 := by
  rw [lawAfterMergers, integral_eq_zero_of_ae]
  refine Filter.Eventually.of_forall fun h => ite_eq_right fun ⟨h1, h2⟩ => ?_
  have h3 := (hg.along h h1).card
  rw [h2] at h3
  omega

private theorem Lineages.after_succ (hg : Lineages z m bs acc) (hA : IsTreeFamily A) (s : ℕ) :
    lawAfterMergers m bs acc (s + 1) A = (∑ c ∈ A with 1 < #c,
      lawAfterMergers m bs acc s (A.erase c)) / (2 * #z - #A + 1).choose 2 := by
  by_cases hAz : 2 * #z ≤ #A
  · rw [hg.after_eq_zero' hAz, Nat.sub_eq_zero_of_le hAz]
    simp
  by_cases hs : #acc + (s + 1) = #A
  swap
  · rw [hg.after_eq_zero hs, sum_eq_zero, zero_div]
    intro c hc
    refine hg.after_eq_zero fun h => hs ?_
    rw [card_erase_of_mem (mem_filter.1 hc).1] at h
    have := card_pos.2 ⟨c, (mem_filter.1 hc).1⟩
    omega
  have hcard := hg.card
  have hsm : s + 1 < m := by omega
  have hsm' : s < m - 1 := by omega
  rw [show 2 * #z - #A + 1 = m - s by omega]
  have hC : ((m - s).choose 2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ m - s by omega)).ne'
  rw [eq_div_iff hC]
  simp only [lawAfterMergers, integral_randomJoining, ← sum_div, div_mul_eq_mul_div]
  congr 1
  have key := sum_mul_card_eq_sum_update (fun h : RankedHistory m =>
    if s + 1 < m ∧ acc ∪ cladesAlong bs h (s + 1) = A then (1 : ℝ) else 0) ⟨s, hsm'⟩
  refine key.trans ?_
  rw [sum_comm (t := (univ : Finset (RankedHistory m)))]
  refine sum_congr rfl fun h _ => ?_
  have hgs := hg.along h (show s < m by omega)
  simp only [hsm, show s < m by omega, true_and]
  rw [← hgs.sum_pairs hA]
  refine sum_congr rfl fun q _ => ?_
  have hsame : ∀ i : Fin (m - 1), (i : ℕ) < s → Function.update h ⟨s, hsm'⟩ q i = h i :=
    fun i hi => Function.update_of_ne (fun e => by rw [e] at hi; exact lt_irrefl _ hi) _ _
  rw [cladesAlong_succ', ← union_assoc, mergeAlong_succ' _ hsm', Function.update_self,
    mergeAlong_congr hsame, cladesAlong_congr hsame, ← (hgs.merge q).2.2]

/-! ### The law at the top of a branch -/

-- Species tree with distinct leaves. No species labels two leaves: at each node the two subtrees
-- have distinct leaves and no species in common.
def SpeciesTree.DistinctLeaves : SpeciesTree n → Prop
  | leaf _ => True
  | node l r _ => l.DistinctLeaves ∧ r.DistinctLeaves ∧ Disjoint l.taxa r.taxa

-- The lineages of two populations with different species.
private theorem Lineages.union {z' : Finset (Fin n)} {m' : ℕ} {bs' : List (Finset (Fin n))}
    {acc' : Finset (Finset (Fin n))} (hg : Lineages z m bs acc) (hg' : Lineages z' m' bs' acc')
    (hz : Disjoint z z') : Lineages (z ∪ z') (m + m') (bs ++ bs') (acc ∪ acc') := by
  have hdis : ∀ B ∈ acc, ∀ D ∈ acc', Disjoint B D := fun B hB D hD =>
    (hz.mono_left (hg.subset B hB)).mono_right (hg'.subset D hD)
  refine ⟨by simp [hg.length, hg'.length], by have := hg.pos; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_append.2 ⟨hg.disj, hg'.disj, fun B hB D hD =>
      hdis B (hg.current B hB) D (hg'.current D hD)⟩
  · intro B hB
    exact mem_union.2 ((List.mem_append.1 hB).imp (hg.current B) (hg'.current B))
  · intro B hB
    exact (mem_union.1 hB).elim (hg.nonempty B) (hg'.nonempty B)
  · intro B hB
    exact (mem_union.1 hB).elim (fun h => (hg.subset B h).trans subset_union_left)
      fun h => (hg'.subset B h).trans subset_union_right
  · intro B hB
    rcases mem_union.1 hB with h | h
    · obtain ⟨X, hX, hBX⟩ := hg.cover B h
      exact ⟨X, List.mem_append_left _ hX, hBX⟩
    · obtain ⟨X, hX, hBX⟩ := hg'.cover B h
      exact ⟨X, List.mem_append_right _ hX, hBX⟩
  · intro B hB hc
    rcases mem_union.1 hB with h | h
    · obtain ⟨X, hX, Y, hY, h1, h2⟩ := hg.split B h hc
      exact ⟨X, mem_union_left _ hX, Y, mem_union_left _ hY, h1, h2⟩
    · obtain ⟨X, hX, Y, hY, h1, h2⟩ := hg'.split B h hc
      exact ⟨X, mem_union_right _ hX, Y, mem_union_right _ hY, h1, h2⟩
  · rw [card_union_of_disjoint hz, card_union_of_disjoint (disjoint_left.2 fun B hB hB' => ?_)]
    · have := hg.card
      have := hg'.card
      omega
    · obtain ⟨a, ha⟩ := hg.nonempty B hB
      exact disjoint_left.1 (hdis B hB B hB') ha ha

-- The law of the lineages leaving a branch only sees partial genealogies.
private theorem exitLaw_congr : ∀ (T : SpeciesTree n), T.DistinctLeaves →
    ∀ {k k' : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ},
      (∀ m bs acc, Lineages T.taxa m bs acc → k m bs acc = k' m bs acc) → exitLaw T k = exitLaw T k'
  | .leaf i, _, k, k', h => h _ _ _ (by
      refine ⟨rfl, le_rfl, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [SpeciesTree.taxa])
  | .node l r t, ⟨hl, hr, hd⟩, k, k', h => by
    refine exitLaw_congr l hl fun ml bl al hgl => exitLaw_congr r hr fun mr br ar hgr => ?_
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_Icc.1 hj
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun h' => h _ _ _ ?_)
    have := (hgl.union hgr hd).along h' (show ml + mr - j < ml + mr by omega)
    rwa [show ml + mr - (ml + mr - j) = j by omega] at this

private theorem exitLaw_const_mul (c : ℝ) : ∀ (T : SpeciesTree n)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ),
      exitLaw T (fun m bs acc => c * k m bs acc) = c * exitLaw T k
  | .leaf _, _ => rfl
  | .node l r t, k => by
    simp only [exitLaw]
    rw [← exitLaw_const_mul c l]
    refine congrArg _ (funext fun ml => funext fun bl => funext fun al => ?_)
    rw [← exitLaw_const_mul c r]
    refine congrArg _ (funext fun mr => funext fun br => funext fun ar => ?_)
    simp only [branchStep, integral_const_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring

private theorem exitLaw_sum {ι : Type*} (s : Finset ι) (T : SpeciesTree n)
    (k : ι → ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    exitLaw T (fun m bs acc => ∑ i ∈ s, k i m bs acc) = ∑ i ∈ s, exitLaw T (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exitLaw_const_mul 0 T fun _ _ _ => 0
  | insert i s hi ih => simp only [sum_insert hi, exitLaw_add, ih]

/-- **Law of the clusters at the top of a branch.** For a species tree `T` with nonnegative branch
lengths, one gene sampled per species, this is the probability that the clusters formed in the
populations of `T`, up to the top of its root branch and including the sampled genes themselves, are
exactly the family `A`. For other branch lengths it is the value of the same formula, `exitLaw`. -/
noncomputable def clusterLaw (T : SpeciesTree n) (A : Finset (Finset (Fin n))) : ℝ :=
  exitLaw T fun _ _ acc => if acc = A then 1 else 0

/-- **Law of the clusters after `s` mergers in an ancestral population.** The lineages leaving the
tops of the root branches of the species trees `l` and `r` enter their common ancestral population
and merge there by random joining. For nonnegative branch lengths this is the probability that more
than `s` lineages enter and that the clusters formed in `l`, in `r` and by the first `s` mergers of
the ancestral population are exactly the family `A`. The length of the ancestral branch plays no
role. -/
noncomputable def mergeLaw (l r : SpeciesTree n) (s : ℕ) (A : Finset (Finset (Fin n))) : ℝ :=
  exitLaw l fun ml bl al => exitLaw r fun mr br ar =>
    ∫ h, (if s < ml + mr ∧ al ∪ ar ∪ cladesAlong (bl ++ br) h s = A then 1 else 0)
      ∂randomJoining (ml + mr)

private theorem mergeLaw_def (l r : SpeciesTree n) (s : ℕ) (A : Finset (Finset (Fin n))) :
    mergeLaw l r s A = exitLaw l fun ml bl al => exitLaw r fun mr br ar =>
      lawAfterMergers (ml + mr) (bl ++ br) (al ∪ ar) s A := rfl

private theorem exitLaw_exitLaw_congr {l r : SpeciesTree n} (hl : l.DistinctLeaves)
    (hr : r.DistinctLeaves) (hd : Disjoint l.taxa r.taxa)
    {k k' : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) →
      ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ}
    (h : ∀ ml bl al mr br ar, Lineages l.taxa ml bl al → Lineages r.taxa mr br ar →
      Lineages (l.taxa ∪ r.taxa) (ml + mr) (bl ++ br) (al ∪ ar) →
        k ml bl al mr br ar = k' ml bl al mr br ar) :
    (exitLaw l fun ml bl al => exitLaw r fun mr br ar => k ml bl al mr br ar) =
      exitLaw l fun ml bl al => exitLaw r fun mr br ar => k' ml bl al mr br ar :=
  exitLaw_congr l hl fun _ _ _ hgl => exitLaw_congr r hr fun _ _ _ hgr =>
    h _ _ _ _ _ _ hgl hgr (hgl.union hgr hd)

section Recursion

variable {l r : SpeciesTree n}

/-- **Cluster law before the first merger.** Let `l` and `r` be species trees with distinct leaves
and no common species. For a family `A` let `A_l` and `A_r` be the subfamilies of its sets of genes
from `l` and from `r`. If `A = A_l ∪ A_r`, then the clusters present before the first merger in the
population above `l` and `r` are `A` with probability `clusterLaw l A_l * clusterLaw r A_r`;
otherwise the probability is `0`. The identity holds for all real branch lengths; the values are
probabilities when these are nonnegative.

Source: derived here. -/
theorem mergeLaw_zero (hl : l.DistinctLeaves) (hr : r.DistinctLeaves)
    (hd : Disjoint l.taxa r.taxa) (A : Finset (Finset (Fin n))) :
    mergeLaw l r 0 A = if A.filter (· ⊆ l.taxa) ∪ A.filter (· ⊆ r.taxa) = A then
      clusterLaw l (A.filter (· ⊆ l.taxa)) * clusterLaw r (A.filter (· ⊆ r.taxa)) else 0 := by
  have key : mergeLaw l r 0 A = exitLaw l fun _ _ al => exitLaw r fun _ _ ar =>
      (if A.filter (· ⊆ l.taxa) ∪ A.filter (· ⊆ r.taxa) = A then 1 else 0) *
        ((if al = A.filter (· ⊆ l.taxa) then 1 else 0) *
          if ar = A.filter (· ⊆ r.taxa) then 1 else 0) := by
    rw [mergeLaw_def]
    refine exitLaw_exitLaw_congr hl hr hd fun ml bl al mr br ar hgl hgr hg => ?_
    rw [hg.after_zero]
    have hal : ∀ B ∈ al, ¬ B ⊆ r.taxa := fun B hB h => by
      obtain ⟨a, ha⟩ := hgl.nonempty B hB
      exact disjoint_left.1 hd (hgl.subset B hB ha) (h ha)
    have har : ∀ B ∈ ar, ¬ B ⊆ l.taxa := fun B hB h => by
      obtain ⟨a, ha⟩ := hgr.nonempty B hB
      exact disjoint_left.1 hd (h ha) (hgr.subset B hB ha)
    have h1 : (al ∪ ar).filter (· ⊆ l.taxa) = al := by
      ext B
      simp only [mem_filter, mem_union]
      exact ⟨fun h => h.1.resolve_right fun h' => har B h' h.2, fun h => ⟨.inl h, hgl.subset B h⟩⟩
    have h2 : (al ∪ ar).filter (· ⊆ r.taxa) = ar := by
      ext B
      simp only [mem_filter, mem_union]
      exact ⟨fun h => h.1.resolve_left fun h' => hal B h' h.2, fun h => ⟨.inr h, hgr.subset B h⟩⟩
    by_cases hA : al ∪ ar = A
    · subst hA
      simp [h1, h2]
    · rw [ite_eq_right hA]
      by_cases h : A.filter (· ⊆ l.taxa) ∪ A.filter (· ⊆ r.taxa) = A
      · by_cases hal' : al = A.filter (· ⊆ l.taxa)
        · by_cases har' : ar = A.filter (· ⊆ r.taxa)
          · exact absurd (by rw [hal', har', h]) hA
          · simp [har']
        · simp [hal']
      · simp [h]
  rw [key]
  simp only [exitLaw_const_mul]
  split_ifs with h
  · simp only [one_mul]
    have := exitLaw_const_mul (clusterLaw r (A.filter (· ⊆ r.taxa))) l
      fun _ _ al => if al = A.filter (· ⊆ l.taxa) then 1 else 0
    rw [clusterLaw, mul_comm, ← this]
    exact congrArg _ (funext fun _ => funext fun _ => funext fun _ => mul_comm _ _)
  · rw [zero_mul]

/-- **Recursion of the cluster law on the number of mergers.** Let `l` and `r` be species trees with
distinct leaves and no common species, and let `z` be the set of their species. Let `A` be a family
of nonempty sets of sampled genes in which any two sets are nested or disjoint and every set with
two or more elements is the union of two disjoint sets of `A`. Then the probability that the
clusters are `A` after `s + 1` mergers in the population above `l` and `r` is the sum, over the sets
`c` of `A` with two or more elements, of the probabilities that they are `A` without `c` after `s`
mergers, divided by `C(m + 1, 2)` with `m = 2 |z| - |A|` (`0` if `|A| ≥ 2 |z|`), the number of
lineages left when the clusters are `A`. The identity holds for all real branch lengths; the values
are probabilities when these are nonnegative.

Source: derived here. -/
theorem mergeLaw_succ (hl : l.DistinctLeaves) (hr : r.DistinctLeaves)
    (hd : Disjoint l.taxa r.taxa) (hA : IsTreeFamily A) (s : ℕ) :
    mergeLaw l r (s + 1) A = (∑ c ∈ A with 1 < #c, mergeLaw l r s (A.erase c)) /
      (2 * #(l.taxa ∪ r.taxa) - #A + 1).choose 2 := by
  simp only [mergeLaw_def]
  rw [exitLaw_exitLaw_congr hl hr hd fun ml bl al mr br ar _ _ hg => hg.after_succ hA s]
  simp only [div_eq_inv_mul, exitLaw_const_mul, exitLaw_sum]

-- Impossible families. Let `l` and `r` be species trees with distinct leaves and no common species.
-- If the family `A` has a set `c` with two or more elements that is not the union of two disjoint
-- sets of `A`, then the clusters after `s` mergers in the population above `l` and `r` are `A` with
-- probability `0`: `mergeLaw l r s A = 0`, for all real branch lengths.
theorem mergeLaw_eq_zero (hl : l.DistinctLeaves) (hr : r.DistinctLeaves)
    (hd : Disjoint l.taxa r.taxa) (s : ℕ) (hc : c ∈ A) (hc1 : 1 < #c)
    (h : ∀ X ∈ A, ∀ Y ∈ A, Disjoint X Y → X ∪ Y ≠ c) : mergeLaw l r s A = 0 := by
  have h0 : ∀ T : SpeciesTree n, exitLaw T (fun _ _ _ => 0) = 0 := fun T => by
    simpa using exitLaw_const_mul 0 T fun _ _ _ => 0
  rw [mergeLaw_def, exitLaw_exitLaw_congr hl hr hd (k' := fun _ _ _ _ _ _ => 0)]
  · simp only [h0]
  · intro ml bl al mr br ar _ _ hg
    rw [lawAfterMergers, integral_eq_zero_of_ae]
    refine Filter.Eventually.of_forall fun h' => ite_eq_right fun ⟨h1, h2⟩ => ?_
    obtain ⟨X, hX, Y, hY, hdis, hu⟩ := (hg.along h' h1).split c (h2 ▸ hc) hc1
    exact h X (h2 ▸ hX) Y (h2 ▸ hY) hdis hu

-- The number of lineages is at most the number of species.
private theorem Lineages.le_card (hg : Lineages z m bs acc) : m ≤ #z := by
  have h1 : bs.toFinset ⊆ acc := fun B hB => hg.current B (List.mem_toFinset.1 hB)
  have hnd : bs.Nodup := hg.disj.imp_of_mem fun hB _ hd e => by
    obtain ⟨a, ha⟩ := hg.nonempty _ (hg.current _ hB)
    exact disjoint_left.1 hd ha (e ▸ ha)
  have h2 := card_le_card h1
  rw [List.toFinset_card_of_nodup hnd, hg.length] at h2
  have := hg.card
  omega

/-- **Law at the top of a branch by the number of mergers.** Let `l` and `r` be species trees over
`n` species with distinct leaves and no common species, `z` the set of their species, `A` a family
of clusters and `m = 2 |z| - |A|` (`0` if `|A| ≥ 2 |z|`). Then the probability that the clusters at
the top of the branch of length `t` above `l` and `r` are `A` is the sum over `s < n` of
`tavareProb (m + s) m t`, Tavaré's formula for the probability that `m + s` lineages have `m`
ancestors a time `t` earlier, times the probability `mergeLaw l r s A` that the clusters are `A`
after `s` mergers. The identity holds for all real branch lengths; the values are probabilities when
these are nonnegative.

Source: derived here. -/
theorem clusterLaw_node (hl : l.DistinctLeaves) (hr : r.DistinctLeaves)
    (hd : Disjoint l.taxa r.taxa) (t : ℝ) (A : Finset (Finset (Fin n))) :
    clusterLaw (.node l r t) A = ∑ s ∈ range n,
      tavareProb (2 * #(l.taxa ∪ r.taxa) - #A + s) (2 * #(l.taxa ∪ r.taxa) - #A) t *
        mergeLaw l r s A := by
  have key : clusterLaw (.node l r t) A = exitLaw l fun ml bl al => exitLaw r fun mr br ar =>
      ∑ s ∈ range n,
        tavareProb (2 * #(l.taxa ∪ r.taxa) - #A + s) (2 * #(l.taxa ∪ r.taxa) - #A) t *
          lawAfterMergers (ml + mr) (bl ++ br) (al ∪ ar) s A := by
    refine exitLaw_exitLaw_congr hl hr hd fun ml bl al mr br ar _ _ hg => ?_
    generalize ml + mr = m at hg ⊢
    generalize bl ++ br = bs at hg ⊢
    generalize al ∪ ar = acc at hg ⊢
    have hcard := hg.card
    have hle := hg.le_card
    have hzn : #(l.taxa ∪ r.taxa) ≤ n := by simpa using card_le_univ (l.taxa ∪ r.taxa)
    set j := 2 * #(l.taxa ∪ r.taxa) - #A with hj
    have h1 : branchStep t m bs acc (fun _ _ acc => if acc = A then 1 else 0) =
        ∑ i ∈ Icc 1 m, tavareProb m i t * lawAfterMergers m bs acc (m - i) A := by
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_Icc.1 hi
      simp only [lawAfterMergers, show m - i < m by omega, true_and]
    rw [h1]
    by_cases hAz : 2 * #(l.taxa ∪ r.taxa) ≤ #A
    · simp only [hg.after_eq_zero' hAz, mul_zero, sum_const_zero]
    by_cases hjm : j ≤ m
    · rw [sum_eq_single j, sum_eq_single (m - j)]
      · rw [show j + (m - j) = m by omega]
      · intro s _ hs
        rw [hg.after_eq_zero (by omega), mul_zero]
      · intro h
        exact absurd (mem_range.2 (by omega)) h
      · intro i hi hij
        have hi := mem_Icc.1 hi
        rw [hg.after_eq_zero (by omega), mul_zero]
      · intro h
        exact absurd (mem_Icc.2 (by omega)) h
    · rw [sum_eq_zero, sum_eq_zero]
      · intro s _
        rw [hg.after_eq_zero (by omega), mul_zero]
      · intro i hi
        have hi := mem_Icc.1 hi
        rw [hg.after_eq_zero (by omega), mul_zero]
  rw [key]
  simp only [exitLaw_sum, exitLaw_const_mul]
  rfl

/-- **Probability of a gene tree by the number of mergers in the root population.** Let `l` and `r`
be species trees over `n` species with distinct leaves and no common species, `z` the set of their
species, and `A` a family of `2 |z| - 1` clusters. Then the probability that the gene tree has the
set of clusters `A` under the species tree with the subtrees `l` and `r` at its root is the sum over
`s < n` of the probabilities `mergeLaw l r s A` that the clusters are `A` after `s` mergers in the
root population. The root branch length `t` has no influence. The identity holds for all real branch
lengths; the values are probabilities when these are nonnegative.

Source: derived here. -/
theorem geneTreeProb_node (hl : l.DistinctLeaves) (hr : r.DistinctLeaves)
    (hd : Disjoint l.taxa r.taxa) (t : ℝ) (hAz : #A + 1 = 2 * #(l.taxa ∪ r.taxa)) :
    geneTreeProb (.node l r t) (· = A) = ∑ s ∈ range n, mergeLaw l r s A := by
  have key : geneTreeProb (.node l r t) (· = A) =
      exitLaw l fun ml bl al => exitLaw r fun mr br ar =>
        ∑ s ∈ range n, lawAfterMergers (ml + mr) (bl ++ br) (al ∪ ar) s A := by
    refine exitLaw_exitLaw_congr hl hr hd fun ml bl al mr br ar _ _ hg => ?_
    generalize ml + mr = m at hg ⊢
    generalize bl ++ br = bs at hg ⊢
    generalize al ∪ ar = acc at hg ⊢
    have hcard := hg.card
    have hle := hg.le_card
    have hpos := hg.pos
    have hzn : #(l.taxa ∪ r.taxa) ≤ n := by simpa using card_le_univ (l.taxa ∪ r.taxa)
    rw [sum_eq_single (m - 1)]
    · simp only [lawAfterMergers, show m - 1 < m by omega, true_and]
    · intro s _ hs
      exact hg.after_eq_zero (by omega)
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  rw [key]
  simp only [exitLaw_sum]
  rfl

end Recursion

end MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
