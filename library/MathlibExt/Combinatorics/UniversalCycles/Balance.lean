/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RootAllocation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Turning divisible degrees into equal degrees on the two sides of a transformer
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem seen {V : Type*} [DecidableEq V] {k : ℕ} {f : Fin (2 * k) ↪ V}
    {e : Finset V} (he : e ∈ cycleCopy f) {v : V} (hv : v ∈ e) : ∃ j, f j = v := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, _, h⟩ := Finset.mem_image.mp hv
  exact ⟨j, h⟩

private theorem size_copy {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) {f : Fin (2 * k) ↪ V}
    {e : Finset V} (he : e ∈ cycleCopy f) : e.card = k := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
  exact (Finset.card_image_of_injective _ f.injective).trans
    ((tight_double_cycle_parameters k hk).2.1 _ hs)

private theorem array {I V : Type*} [Fintype I] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (f : I → Fin (2 * k) ↪ V) (dj : (Set.univ : Set I).PairwiseDisjoint fun i ↦ cycleCopy (f i)) :
    let A := Finset.univ.biUnion fun i ↦ cycleCopy (f i)
    HasCyclePartition k A ∧ ∀ v : V, (A.filter (v ∈ ·)).card =
      k * (Finset.univ.filter fun i ↦ ∃ j, f i j = v).card := by
  classical
  have deg (i : I) (v : V) : ((cycleCopy (f i)).filter (v ∈ ·)).card =
      if ∃ j, f i j = v then k else 0 := by
    by_cases h : ∃ j, f i j = v
    · obtain ⟨j, rfl⟩ := h
      rw [ite_eq_left (show ∃ t, f i t = f i j from ⟨j, rfl⟩), cycleCopy, Finset.filter_image,
        Finset.card_image_of_injective _ (Finset.image_injective (f i).injective)]
      have iff' (s : Finset (Fin (2 * k))) : f i j ∈ s.image (f i) ↔ j ∈ s := by
        constructor
        · intro hh
          obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hh
          exact (f i).injective he ▸ hl
        · exact Finset.mem_image_of_mem _
      simpa only [iff'] using (tight_double_cycle_parameters k hk).2.2.1 j
    · have h0 : ((cycleCopy (f i)).filter (v ∈ ·)) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun _ he hv ↦ h (seen he hv))
      simp [h, h0]
  constructor
  · refine ⟨Finset.univ.image f, ?_, Finset.image_biUnion⟩
    intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact dj (Set.mem_univ _) (Set.mem_univ _) (fun h ↦ hne (congrArg f h))
  · intro v
    rw [Finset.filter_biUnion, Finset.card_biUnion (fun i _ j _ h ↦
      (dj (Set.mem_univ i) (Set.mem_univ j) h).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    simp only [deg, Finset.sum_ite, Finset.sum_const, nsmul_zero, add_zero]
    simp [Nat.mul_comm]

/-- **Degree normalization for an exclusive absorber.** In an infinite alphabet, fix a
finite family $H$ of $k$-sets, $k\ge2$, with $2k\mid |H|$ and all vertex degrees divisible
by $k$. For any finite forbidden vertex set $O$ there are two finite families $A, B$, both
partitionable into tight double cycles. The three families $A, B, H$ are pairwise edge-disjoint,
every edge of $A$ or $B$ uses a vertex outside $O$, and $H\cup A$ and $B$ have exactly equal
vertex degrees at every vertex. Thus the remaining transformer problem only needs exchanges
preserving ordinary degrees, rather than congruences.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; rectangular degree normalization)][glockKuhnLoOsthus2023]. -/
public theorem balanced_cycle_sides {V : Type*} [Infinite V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = k) (hc : 2 * k ∣ H.card)
    (hd : ∀ x, k ∣ (H.filter (x ∈ ·)).card) (O : Finset V) :
    ∃ A B : Finset (Finset V), HasCyclePartition k A ∧ HasCyclePartition k B ∧
      Disjoint H A ∧ Disjoint (H ∪ A) B ∧ (∀ e ∈ A ∪ B, ∃ x ∈ e, x ∉ O) ∧
      ∀ x, ((H ∪ A).filter (x ∈ ·)).card = (B.filter (x ∈ ·)).card := by
  classical
  obtain ⟨m, hm⟩ := hc
  let C := Fin m × Fin (2 * k)
  let J := Fin (2 * k - 1)
  obtain ⟨root, roots, demand⟩ := allocate_cycle_roots (by omega) H hH
    (hm.trans (Nat.mul_comm ..)) hd
  let used := O ∪ H.biUnion id
  let inst : Infinite {v : V // v ∉ used} := used.finite_toSet.infinite_compl.to_subtype
  let fresh : (C × J) ↪ V := (((Fintype.equivFin (C × J)).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding {v : V // v ∉ used})).trans (Function.Embedding.subtype (· ∉ used))
  have newV (z : C × J) : fresh z ∉ used :=
    (Infinite.natEmbedding {v : V // v ∉ used} (Fintype.equivFin (C × J) z).val).property
  have old (i : C) : root i ∈ used := Finset.mem_union_right _ (roots i)
  have ne (z : C × J) (i : C) : fresh z ≠ root i := fun h ↦ newV z (h.symm ▸ old i)
  let row (i : Fin m × J) : Fin (2 * k) ↪ V := ⟨fun t ↦ fresh ((i.1, t), i.2), fun a b h ↦
    congrArg (fun z : C × J ↦ z.1.2) (fresh.injective h)⟩
  let colVal (i : C) (t : Fin (2 * k)) := if t.val = 0 then root i else
    fresh (i, (⟨t.val - 1, by have ht := t.isLt; omega⟩ : J))
  have ci (i : C) : Function.Injective (colVal i) := by
    intro a b h
    have ha := a.isLt; have hb := b.isLt
    dsimp only [colVal] at h
    split_ifs at h <;>
      first
      | exact (ne _ _ h).elim
      | exact (ne _ _ h.symm).elim
      | exact Fin.ext (by
          have hh := congrArg (fun z : C × J ↦ z.2.val) (fresh.injective h); dsimp at hh; omega)
      | exact Fin.ext (by omega)
  let col (i : C) : Fin (2 * k) ↪ V := ⟨colVal i, ci i⟩
  have chr (i : C) (v : V) : (∃ t, col i t = v) ↔ root i = v ∨ ∃ j, fresh (i, j) = v := by
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t.val = 0
      · exact Or.inl (by simp [col, colVal, ht, Function.Embedding.coeFn_mk])
      · exact Or.inr ⟨⟨t.val - 1, by have h := t.isLt; omega⟩, by
          simp only [col, colVal, ht, ↓reduceIte, Function.Embedding.coeFn_mk]⟩
    · rintro (h | ⟨j, h⟩)
      · exact ⟨⟨0, by omega⟩, by simpa [col, colVal, Function.Embedding.coeFn_mk] using h⟩
      · let t : Fin (2 * k) := ⟨j.val + 1, by have hh := j.isLt; omega⟩
        exact ⟨t, by simpa [col, colVal, t, Function.Embedding.coeFn_mk] using h⟩
  have rowHit (i : Fin m × J) (t : Fin (2 * k)) : row i t = fresh ((i.1, t), i.2) := rfl
  let A := Finset.univ.biUnion fun i ↦ cycleCopy (row i)
  let B := Finset.univ.biUnion fun i ↦ cycleCopy (col i)
  have dr : (Set.univ : Set (Fin m × J)).PairwiseDisjoint fun i ↦ cycleCopy (row i) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [size_copy hk he]; omega)
    obtain ⟨a, rfl⟩ := seen he hv
    obtain ⟨b, eq⟩ := seen hj hv
    exact hne (congrArg (fun z : C × J ↦ (z.1.1, z.2)) (fresh.injective eq.symm))
  have colFresh (i : C) (e : Finset V) (he : e ∈ cycleCopy (col i)) :
      ∃ v ∈ e, ∃ j, fresh (i, j) = v := by
    by_contra! h
    have hsub : e ⊆ {root i} := fun v hv ↦ Finset.mem_singleton.mpr
      (((chr _ _).mp (seen he hv)).resolve_right (by simpa using h v hv)).symm
    have hh := Finset.card_le_card hsub; rw [size_copy hk he, Finset.card_singleton] at hh; omega
  have dc : (Set.univ : Set C).PairwiseDisjoint fun i ↦ cycleCopy (col i) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨v, hv, l, rfl⟩ := colFresh i e he
    obtain h | ⟨a, h⟩ := (chr _ _).mp (seen hj hv)
    · exact ne _ _ h.symm
    · exact hne (congrArg Prod.fst (fresh.injective h.symm))
  obtain ⟨pA, degA⟩ := array hk row dr
  obtain ⟨pB, degB⟩ := array hk col dc
  have outside (e : Finset V) (he : e ∈ A ∪ B) : ∃ v ∈ e, v ∉ used := by
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [size_copy hk hi]; omega)
      obtain ⟨a, rfl⟩ := seen hi hv
      exact ⟨_, hv, newV _⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨v, hv, j, rfl⟩ := colFresh i e hi
      exact ⟨_, hv, newV _⟩
  have dis : Disjoint H (A ∪ B) := Finset.disjoint_left.mpr fun e he hab ↦ by
    obtain ⟨v, hv, hnot⟩ := outside e hab
    exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hv⟩))
  have cross : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e hA hB
    obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨j, _, hb⟩ := Finset.mem_biUnion.mp hB
    have sub (v : V) (hv : v ∈ e) : v = fresh (j, i.2) := by
      obtain ⟨t, rfl⟩ := seen ha hv
      obtain h | ⟨l, h⟩ := (chr _ _).mp (seen hb hv)
      · exact False.elim (ne _ _ h.symm)
      · have eq := fresh.injective h
        have hr : l = i.2 := congrArg Prod.snd eq
        exact h.symm.trans (congrArg (fun t ↦ fresh (j, t)) hr)
    have hh := Finset.card_le_card (show e ⊆ {fresh (j, i.2)} from
      fun v hv ↦ Finset.mem_singleton.mpr (sub v hv))
    rw [size_copy hk ha, Finset.card_singleton] at hh; omega
  obtain ⟨hHA, hHB⟩ := Finset.disjoint_union_right.mp dis
  refine ⟨A, B, pA, pB, hHA, Finset.disjoint_union_left.mpr ⟨hHB, cross⟩, fun e he ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hn⟩ := outside e he
    exact ⟨v, hv, fun h ↦ hn (Finset.mem_union_left _ h)⟩
  · intro x
    rw [Finset.filter_union, Finset.card_union_of_disjoint (hHA.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)), degA, degB, ← demand x]
    by_cases hx : ∃ z, fresh z = x
    · obtain ⟨⟨i, l⟩, rfl⟩ := hx
      have ho : (Finset.univ.filter fun j ↦ root j = fresh (i, l)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ h ↦ ne _ _ h.symm
      have hrow : (Finset.univ.filter fun j ↦ ∃ t, row j t = fresh (i, l)) = {(i.1, l)} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨t, h⟩
          exact congrArg (fun a : C × J ↦ (a.1.1, a.2)) (fresh.injective h)
        · rintro rfl; exact ⟨i.2, rfl⟩
      have hcol : (Finset.univ.filter fun j ↦ ∃ t, col j t = fresh (i, l)) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, chr, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim (fun h ↦ (ne _ _ h.symm).elim)
          (fun ⟨t, h⟩ ↦ congrArg Prod.fst (fresh.injective h)), fun h ↦ h ▸ Or.inr ⟨l, rfl⟩⟩
      simp [ho, hrow, hcol]
    · have hr : (Finset.univ.filter fun i ↦ ∃ j, row i j = x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ⟨j, h⟩ ↦ hx ⟨_, h⟩
      have he : (Finset.univ.filter fun i ↦ ∃ j, col i j = x) =
          Finset.univ.filter (root · = x) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, chr]
        exact or_iff_left (fun ⟨j, h⟩ ↦ hx ⟨_, h⟩)
      simp [hr, he]

/-- **Divisibility of a tight-cycle partition.** If a finite family $H$ partitions into
injective tight $k$-cycles of length $2k$, with $k\ge2$, its edge count is divisible by
$2k$ and its degree at every vertex is divisible by $k$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight-cycle
divisibility)][glockJoosKuhnOsthus2020]. -/
public theorem cycle_partition_degree_conditions {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset V)} (hp : HasCyclePartition k H) :
    2 * k ∣ H.card ∧ ∀ v, k ∣ (H.filter (v ∈ ·)).card := by
  classical
  obtain ⟨C, dj, rfl⟩ := hp
  constructor
  · rw [Finset.card_biUnion dj]
    apply Finset.dvd_sum
    intro f _
    rw [cycleCopy, Finset.card_image_of_injective _ (Finset.image_injective f.injective),
      (tight_double_cycle_parameters k hk).1]
  · intro v
    have h := (array hk (fun i : ↥C ↦ i.val) (fun i _ j _ h ↦
      dj i.property j.property fun he ↦ h (Subtype.ext he))).2 v
    have eq : (Finset.univ.biUnion fun i : ↥C ↦ cycleCopy i.val) = C.biUnion cycleCopy := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, he⟩ ↦ ⟨i.val, i.property, he⟩, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he⟩⟩
    rw [eq] at h
    exact ⟨_, h⟩

end MathlibExt.Combinatorics.UniversalCycles
