/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.OrderedRoot
import MathlibExt.Combinatorics.UniversalCycles.LinkPath

/-!
# Sparse double-cycle corrections with both root endpoints exterior
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem order_ends {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (e S : Finset V) (size : e.card = k) (two : 2 ≤ (e \ S).card) :
    ∃ w : Fin k ↪ V, Finset.univ.image w = e ∧ w ⟨0, by omega⟩ ∉ S ∧ w ⟨k - 1, by omega⟩ ∉ S := by
  classical
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp two
  obtain ⟨w, im, first, last⟩ := order_edge_with_endpoints hk e size a b (Finset.mem_sdiff.mp ha).1
    (Finset.mem_sdiff.mp hb).1 ab
  exact ⟨w, im, first.symm ▸ (Finset.mem_sdiff.mp ha).2, last.symm ▸ (Finset.mem_sdiff.mp hb).2⟩

private theorem drop_window {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k) (S Y : Finset V)
    (ys : Y ⊆ S) (f : Fin (2 * k) ↪ V) (w : Fin k ↪ V) (e : Finset V) (im : Finset.univ.image w = e)
    (root : ∀ i : Fin k, f ⟨i.val, by have h := i.isLt; omega⟩ = w i)
    (second : ∀ i, k ≤ i.val → f i ∈ Y)
    (left : w ⟨0, by omega⟩ ∉ S) (right : w ⟨k - 1, by omega⟩ ∉ S) :
    e ∈ cycleCopy f ∧ ∀ s ∈ cycleCopy f, s ≠ e →
      (s \ S).card < (e \ S).card ∧ (s ∩ Y).Nonempty := by
  classical
  let slot (i : Fin k) : Fin (2 * k) := ⟨i.val, by have h := i.isLt; omega⟩
  let D := Finset.univ.image slot
  have rd : D.image f = e := by
    dsimp only [D]; rw [Finset.image_image, ← im]; exact Finset.image_congr (fun i _ ↦ root i)
  have block := first_block_endpoints hk
  refine ⟨rd ▸ Finset.mem_image_of_mem (Finset.image f) block.1, ?_⟩
  intro s hs ne
  obtain ⟨T, edge, rfl⟩ := Finset.mem_image.mp hs
  have located {v} (hv : v ∈ T.image f) : v ∈ e ∨ v ∈ Y := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases early : i.val < k
    · let j : Fin k := ⟨i.val, early⟩
      have eq : f i = w j := root j
      exact Or.inl (eq.symm ▸ im ▸ Finset.mem_image_of_mem w (Finset.mem_univ j))
    · exact Or.inr (second i (by omega))
  have inc : T.image f \ S ⊆ e \ S := by
    intro v hv; obtain ⟨vT, vs⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨(located vT).resolve_right (fun h ↦ vs (ys h)), vs⟩
  have endMem (i : Fin k) (out : w i ∉ S) (same : T.image f \ S = e \ S) : slot i ∈ T := by
    have we := im ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)
    have here := (Finset.mem_sdiff.mp (same.symm ▸ Finset.mem_sdiff.mpr ⟨we, out⟩)).1
    obtain ⟨j, jT, eq⟩ := Finset.mem_image.mp here
    have ji : j = slot i := f.injective (eq.trans (root i).symm)
    exact ji ▸ jT
  constructor
  · apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc, fun same ↦ ?_⟩)
    have td := block.2 T edge (endMem _ left same) (endMem _ right same)
    exact ne ((congrArg (Finset.image f) td).trans rd)
  · have card : (T.image f).card = e.card := by
      rw [Finset.card_image_of_injective _ f.injective, ← im,
        Finset.card_image_of_injective _ w.injective]
      simpa using (tight_double_cycle_parameters k hk).2.1 T edge
    by_contra absent
    apply ne (Finset.eq_of_subset_of_card_le (fun v h ↦ (located h).resolve_right
      (fun y ↦ absent ⟨v, Finset.mem_inter.mpr ⟨h, y⟩⟩)) card.ge)

/-- **Prescribed endpoint rows for descending cycle correction.** Fix $k\ge2$ and
$a,t>0$. For suitable $d>0,N$ take ordered $k$-set roots of common exterior count $j$
at $n\ge N$, with both endpoints outside $S$ and maximum $(k-1)$-degree at most
$\lfloor n/d\rfloor$. Any at most $k$ constraints of size $k-1$ with exterior counts
below $j$ have at least $\lfloor n/a\rfloor$ common extending vertices in $Y\subseteq S$
for $G$. Disjoint double-cycle edge families realize those orders in their first blocks,
with second blocks in $Y$. Every nonroot window lies in $G$, meets $Y$ and has exterior
count below $j$. Their whole union has maximum $(k-1)$-degree at most $\lfloor n/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; prescribed ordering)][glockKuhnLoOsthus2023]. -/
public theorem ordered_high_cycle_rows (k a t : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (L G : Finset (Finset (Fin n))) (S Y : Finset (Fin n))
      (j : ℕ) (w : ↥L → (Fin k ↪ Fin n)), Y ⊆ S →
      (∀ i, Finset.univ.image (w i) = i.val) → (∀ e ∈ L, (e \ S).card = j) →
      (∀ i, w i ⟨0, by omega⟩ ∉ S) → (∀ i, w i ⟨k - 1, by omega⟩ ∉ S) →
      (∀ s : Finset (Fin n), s.card = k - 1 → (L.filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ k →
        (∀ s ∈ T, s.card = k - 1 ∧ (s \ S).card < j) →
          n / a ≤ (Y.filter fun z ↦ ∀ s ∈ T, insert z s ∈ G).card) →
      ∃ f : ↥L → (Fin (2 * k) ↪ Fin n),
        (∀ i (j : Fin k), f i ⟨j.val, by have h := j.isLt; omega⟩ = w i j) ∧
        (∀ i j, k ≤ j.val → f i j ∈ Y) ∧ (∀ i, i.val ∈ cycleCopy (f i) ∧
          ∀ e ∈ cycleCopy (f i), e ≠ i.val → e ∈ G ∧ (e \ S).card < j ∧ (e ∩ Y).Nonempty) ∧
        (∀ i l, i ≠ l → Disjoint (cycleCopy (f i)) (cycleCopy (f l))) ∧
        ∀ s : Finset (Fin n), s.card = k - 1 →
          ((Finset.univ.biUnion fun i ↦ cycleCopy (f i)).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨d, N, hd, extend⟩ := sparse_ordered_cycle_extensions k a t hk ha ht
  refine ⟨d, N, hd, ?_⟩
  intro n hn L G S Y j w ys image shape left right deg supply
  let extra := Finset.univ.filter fun e : Finset (Fin n) ↦ j ≤ (e \ S).card
  let aug := G ∪ extra
  have full (T : Finset (Finset (Fin n))) (small : T.card ≤ k) (sizes : ∀ s ∈ T, s.card = k - 1) :
      n / a ≤ (Y.filter fun z ↦ ∀ s ∈ T, insert z s ∈ aug).card := by
    let low := T.filter fun s ↦ (s \ S).card < j
    apply (supply low ((Finset.card_filter_le ..).trans small) (fun s h ↦
      ⟨sizes s (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩)).trans
        (Finset.card_le_card ?_)
    intro v hv; obtain ⟨vy, ok⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨vy, fun s hs ↦ ?_⟩
    by_cases h : (s \ S).card < j
    · exact Finset.mem_union_left _ (ok s (Finset.mem_filter.mpr ⟨hs, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Nat.le_of_not_gt h).trans (Finset.card_le_card (Finset.sdiff_subset_sdiff
          (Finset.subset_insert v s) Finset.Subset.rfl))⟩)
  obtain ⟨f, root, second, legal, sep, cost⟩ := extend n hn L aug Y w image deg full
  have progress (i : ↥L) := drop_window hk S Y ys (f i) (w i) i.val (image i) (root i) (second i)
    (left i) (right i)
  refine ⟨f, root, second, fun i ↦ ⟨(progress i).1, fun e he ne ↦ ?_⟩, sep, cost⟩
  obtain ⟨lt, meet⟩ := (progress i).2 e he ne
  rw [shape _ i.property] at lt
  exact ⟨(Finset.mem_union.mp (legal i e he ne)).resolve_right
    (fun h ↦ lt.not_ge (Finset.mem_filter.mp h).2), lt, meet⟩

/-- **Lower-layer correction of sparse multiple-exterior roots.** Fix $k\ge2$ and positive
$a,t$. For some $d>0,N$, consider $k$-set roots on $n\ge N$ vertices, each with exactly
$j\ge2$ vertices outside $S$, of maximum $(k-1)$-degree at most $\lfloor n/d\rfloor$.
In a pool $Y\subseteq S$ assume every at most $k$ constraints of size $k-1$ with fewer
than $j$ exterior vertices have at least $\lfloor n/a\rfloor$ common extensions into $G$.
Then edge-disjoint double cycles cover all roots. Every other edge used is in $G$, has
fewer exterior vertices and meets $Y$. The maximum $(k-1)$-degree spent by the whole
packing is at most $\lfloor n/t\rfloor$. Both ends of each first block are chosen exterior.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; two-ended descending cycle corrections)][glockKuhnLoOsthus2023]. -/
public theorem sparse_high_cycle_correction (k a t : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (L G : Finset (Finset (Fin n))) (S Y : Finset (Fin n))
      (j : ℕ), Y ⊆ S → 2 ≤ j → (∀ e ∈ L, e.card = k ∧ (e \ S).card = j) →
      (∀ s : Finset (Fin n), s.card = k - 1 → (L.filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ k →
        (∀ s ∈ T, s.card = k - 1 ∧ (s \ S).card < j) →
          n / a ≤ (Y.filter fun z ↦ ∀ s ∈ T, insert z s ∈ G).card) →
      ∃ E ⊆ G, (∀ e ∈ E, (e \ S).card < j ∧ (e ∩ Y).Nonempty) ∧ HasCyclePartition k (L ∪ E) ∧
        ∀ s : Finset (Fin n), s.card = k - 1 → ((L ∪ E).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨d, N, hd, rows⟩ := ordered_high_cycle_rows k a t hk ha ht
  refine ⟨d, N, hd, ?_⟩
  intro n hn L G S Y j ys two shape deg supply
  choose w image left right using fun l : ↥L ↦ order_ends hk l.val S (shape _ l.property).1
    ((shape _ l.property).2.symm ▸ two)
  obtain ⟨f, _, _, progress, sep, cost⟩ := rows n hn L G S Y j w ys image
    (fun e he ↦ (shape e he).2) left right deg supply
  let used := Finset.univ.biUnion fun i ↦ cycleCopy (f i)
  have roots : L ⊆ used := fun e he ↦
    Finset.mem_biUnion.mpr ⟨⟨e, he⟩, Finset.mem_univ _, (progress _).1⟩
  let E := used \ L
  have eq : L ∪ E = used := by
    ext e
    refine ⟨fun h ↦ (Finset.mem_union.mp h).elim (fun h ↦ roots h) (fun h ↦
      (Finset.mem_sdiff.mp h).1), fun h ↦ ?_⟩
    by_cases hl : e ∈ L
    · exact Finset.mem_union_left _ hl
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hl⟩)
  have info (e : Finset (Fin n)) (he : e ∈ E) : e ∈ G ∧ (e \ S).card < j ∧ (e ∩ Y).Nonempty := by
    obtain ⟨hit, fresh⟩ := Finset.mem_sdiff.mp he
    obtain ⟨i, _, ei⟩ := Finset.mem_biUnion.mp hit
    have ne : e ≠ i.val := fun h ↦ fresh (h.symm ▸ i.property)
    exact (progress i).2 e ei ne
  refine ⟨E, fun e he ↦ (info e he).1, fun e he ↦ (info e he).2, eq.symm ▸ ?_,
    fun s hs ↦ eq.symm ▸ cost s hs⟩
  refine ⟨Finset.univ.image f, ?_, Finset.image_biUnion⟩
  intro v hv u hu ne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
  exact sep i l (fun h ↦ ne (congrArg f h))

end MathlibExt.Combinatorics.UniversalCycles
