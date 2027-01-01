/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.HighRoot
public import MathlibExt.Combinatorics.UniversalCycles.SafeCenters
import MathlibExt.Combinatorics.UniversalCycles.LinkPath

/-!
# Local caps on the actual opposite windows of simultaneous descending rows
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem outside_insert {V : Type*} [DecidableEq V] (U e : Finset V) (x : V) (xu : x ∉ U)
    (xe : x ∉ e) : (insert x e \ U).card = (e \ U).card + 1 := by
  have eq : insert x e \ U = insert x (e \ U) := by ext v; simp [Finset.mem_sdiff]; grind
  rw [eq, Finset.card_insert_of_notMem (fun h ↦ xe (Finset.mem_sdiff.mp h).1)]

/-- **Simultaneous descending rows with an actual opposite-face cap.** Fix $r,a,t>0$.
On a sufficiently large alphabet of $n$ vertices, take inner vertices $U$, a child $S$
and a filling pool $Y\subseteq S\subseteq U$. Every tagged root has one prescribed tag
outside $U$ and $r$ inner letters, exactly $j>0$ outside $S$. Suppose the tagged roots
have maximum $r$-degree at most $\lfloor n/d\rfloor$ for a sufficiently large $d$.
For every family of at most $r+1$ constraints of size $r$ with exactly one exterior tag
and at most $j$ letters outside $S$ counting the tag, there are $\lfloor n/a\rfloor$ or
more common extending vertices in $Y$ for the reserve $G$. Then one ordered path per
root covers it at its tag. Its new forward cone edges are legitimate lower-slice edges
in $G$ meeting $Y$. The cones over all forward rows are disjoint, and have maximum
$r$-degree at most $\lfloor n/t\rfloor$. Across the very same rows, each actual opposite
$r$-face occurs at most $\lfloor n/t\rfloor$ times. No inner edge of a real host is needed
to choose the words: provisional inner fans witness the bound and need not be consumed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; tagged cycle incidence caps for projected correction
rows)][glockKuhnLoOsthus2023]. -/
public theorem capped_tagged_slice_rows (r a t : ℕ) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (L G : Finset (Finset (Fin n))) (U S Y : Finset (Fin n))
      (j : ℕ) (x : ↥L → Fin n), Y ⊆ S → S ⊆ U → 0 < j → (∀ i, x i ∉ U) →
      (∀ i : ↥L, x i ∈ i.val ∧ i.val.card = r + 1 ∧ i.val.erase (x i) ⊆ U ∧
        (i.val.erase (x i) \ S).card = j) →
      (∀ s : Finset (Fin n), s.card = r → (L.filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ r + 1 →
        (∀ s ∈ T, s.card = r ∧ (s \ U).card = 1 ∧ (s \ S).card ≤ j) →
          n / a ≤ (Y.filter fun z ↦ ∀ s ∈ T, insert z s ∈ G).card) →
      ∃ p b : ↥L → (Fin (r + (r + 1) - 1) ↪ Fin n), (∀ i l, p i l ∈ U) ∧
        (∀ i l, r ≤ l.val → p i l ∈ Y) ∧ (∀ i l, b i l = p i ⟨if l.val < r then l.val + r
          else l.val - r, by have h := l.isLt; split_ifs <;> omega⟩) ∧
        let F := fun i ↦ (pathCopy r (r + 1) (p i)).image (insert (x i))
        (∀ i : ↥L, i.val ∈ F i ∧ ∀ e ∈ F i, e ≠ i.val → e ∈ G ∧ (e \ S).card < j + 1 ∧
          (e ∩ Y).Nonempty) ∧ (∀ i l, i ≠ l → Disjoint (F i) (F l)) ∧
        ∀ s : Finset (Fin n), s.card = r → ((Finset.univ.biUnion F).filter (s ⊆ ·)).card ≤ n / t ∧
          (Finset.univ.filter fun i ↦ s ∈ pathCopy r (r + 1) (b i)).card ≤ n / t := by
  classical
  let k := r + 1
  have hk : 2 ≤ k := by dsimp only [k]; omega
  obtain ⟨d, N, hd, make⟩ := ordered_high_cycle_rows k a t hk ha ht
  refine ⟨d, N, hd, ?_⟩
  intro n hn L G U S Y j x ys su hj outside shape deg supply
  have xs (i) : x i ∉ S := fun h ↦ outside i (su h)
  have count (i : ↥L) : (i.val \ S).card = j + 1 := by
    have h := outside_insert S (i.val.erase (x i)) (x i) (xs i) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase (shape i).1, (shape i).2.2.2] at h; exact h
  have chooseOrder (i : ↥L) : ∃ w : Fin k ↪ Fin n, Finset.univ.image w = i.val ∧
      w ⟨0, by omega⟩ ∉ S ∧ w (Fin.last r) = x i := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (i.val.erase (x i) \ S).card by
      rw [(shape i).2.2.2]; exact hj)
    obtain ⟨ve, vs⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨ne, vi⟩ := Finset.mem_erase.mp ve
    obtain ⟨w, image, start, last⟩ := order_edge_with_endpoints hk i.val (shape i).2.1 v (x i)
      vi (shape i).1 ne
    exact ⟨w, image, start.symm ▸ vs, last⟩
  choose w image start last using chooseOrder
  let fake := Finset.univ.filter fun e : Finset (Fin n) ↦ (e \ U).card ≠ 1
  let aug := G ∪ fake
  have full (T : Finset (Finset (Fin n))) (small : T.card ≤ k)
      (uniform : ∀ s ∈ T, s.card = k - 1 ∧ (s \ S).card < j + 1) :
      n / a ≤ (Y.filter fun z ↦ ∀ s ∈ T, insert z s ∈ aug).card := by
    let relevant := T.filter fun s ↦ (s \ U).card = 1
    have subset (s) (h : s ∈ relevant) : s.card = r ∧ (s \ U).card = 1 ∧ (s \ S).card ≤ j := by
      have h' := uniform s (Finset.mem_filter.mp h).1
      exact ⟨h'.1, (Finset.mem_filter.mp h).2, Nat.le_of_lt_succ h'.2⟩
    apply (supply relevant ((Finset.card_filter_le ..).trans small) subset).trans
      (Finset.card_le_card ?_)
    · intro z hz
      obtain ⟨zy, ok⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨zy, fun s he ↦ ?_⟩
      by_cases relevantS : (s \ U).card = 1
      · exact Finset.mem_union_left _ (ok s (Finset.mem_filter.mpr ⟨he, relevantS⟩))
      · have eq : insert z s \ U = s \ U := by ext v; simp [Finset.mem_sdiff]; grind
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, eq.symm ▸ relevantS⟩)
  obtain ⟨f, roots, second, legal, dis, budget⟩ := make n hn L aug S Y (j + 1) w ys image
    (fun e he ↦ count ⟨e, he⟩) start (fun i ↦ (last i).symm ▸ xs i) deg full
  choose p b first after swap readCycle using fun i ↦ read_opposite_paths hr (f i)
  let lastPos : Fin (2 * k) := ⟨2 * r + 1, by dsimp only [k]; omega⟩
  let y (i) := f i lastPos
  let F (i) := (pathCopy r (r + 1) (p i)).image (insert (x i))
  let O (i) := pathCopy r (r + 1) (b i)
  let back (i) := (O i).image (insert (y i))
  have atX (i) : f i ⟨r, by dsimp only [k]; omega⟩ = x i := (roots i (Fin.last r)).trans (last i)
  have all (i) : cycleCopy (f i) = F i ∪ back i := by
    have h := readCycle i; rw [atX] at h; exact h
  have late (i : ↥L) (l) (hl : r ≤ l.val) : p i l ∈ Y := by
    rw [after i l hl]; exact second i _ (by change r + 1 ≤ l.val + 1; omega)
  have inside (i : ↥L) (l) : p i l ∈ U := by
    by_cases early : l.val < r
    · let v : Fin r := ⟨l.val, early⟩
      have eq : p i l = w i v.castSucc := (first i v).trans (roots i v.castSucc)
      rw [eq]; apply (shape i).2.2.1
      apply Finset.mem_erase.mpr
      refine ⟨fun same ↦ ?_, image i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have impossible := congrArg Fin.val ((w i).injective (same.trans (last i).symm))
      change l.val = r at impossible; omega
    · exact su (ys (late i l (by omega)))
  have front (i) : F i ⊆ cycleCopy (f i) := (all i).symm ▸ Finset.subset_union_left
  have rear (i) : back i ⊆ cycleCopy (f i) := (all i).symm ▸ Finset.subset_union_right
  have supported (i : ↥L) {s : Finset (Fin n)} (hs : s ∈ pathCopy r (r + 1) (p i)) : s ⊆ U := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    intro z hz; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz; exact inside i _
  have tagCount (i : ↥L) {s : Finset (Fin n)} (hs : s ∈ F i) : (s \ U).card = 1 := by
    obtain ⟨e, h, rfl⟩ := Finset.mem_image.mp hs
    rw [outside_insert U e (x i) (outside i) (fun h' ↦ outside i (supported i h h')),
      Finset.sdiff_eq_empty_iff_subset.mpr (supported i h), Finset.card_empty]
  refine ⟨p, b, inside, late, swap, fun i ↦ ⟨?_, fun e he ne ↦ ?_⟩, fun i l ne ↦
    (dis i l ne).mono (front i) (front l), fun s hs ↦ ⟨?_, ?_⟩⟩
  · have union := (all i) ▸ (legal i).1
    apply (Finset.mem_union.mp union).resolve_right
    intro h
    obtain ⟨s, hs, eq⟩ := Finset.mem_image.mp h
    have member := eq.symm ▸ (shape i).1
    rcases Finset.mem_insert.mp member with bad | bad
    · exact outside i (bad.symm ▸ su (ys (second i lastPos (by dsimp [lastPos, k]; omega))))
    · obtain ⟨v, _, eqs⟩ := Finset.mem_image.mp hs
      obtain ⟨l, _, eqx⟩ := Finset.mem_image.mp (eqs.symm ▸ bad)
      exact outside i (eqx ▸ (swap i _).symm ▸ inside i _)
  · obtain ⟨host, facts⟩ := (legal i).2 e (front i he) ne
    exact ⟨(Finset.mem_union.mp host).resolve_right (fun h ↦ (Finset.mem_filter.mp h).2
      (tagCount i he)), facts⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.biUnion_mono (fun i _ ↦ front i)))).trans (budget s hs)
  · let host := Finset.univ.biUnion fun i ↦ cycleCopy (f i)
    have cap := (opposite_face_capacity O y Finset.univ (fun _ ↦ Finset.mem_univ _) host
      (fun i e he ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, rear i he⟩)
      (fun i l ne ↦ (dis i l ne).mono (rear i) (rear l)) s).2
    apply cap.trans
    exact (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.biUnion_mono (fun i _ ↦ rear i)))).trans (budget s hs)

end MathlibExt.Combinatorics.UniversalCycles
