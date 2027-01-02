/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FanPacking
public import MathlibExt.Combinatorics.UniversalCycles.LinkLift

/-!
# Simultaneous controlled lifting of a supplied system of exterior link paths
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def face {V : Type*} [DecidableEq V] {r q : ℕ} (a : Fin (r + q - 1) ↪ V) (i : Fin q) :=
  Finset.univ.image fun j : Fin r ↦ a ⟨i.val + j.val, by have h := i.isLt; have h' := j.isLt; omega⟩

private theorem face_size {V : Type*} [DecidableEq V] {r q : ℕ} (a : Fin (r + q - 1) ↪ V)
    (i : Fin q) : (face a i).card = r := by
  dsimp only [face]
  rw [Finset.card_image_of_injective _ (fun x y he ↦ Fin.ext (by
    have h := congrArg Fin.val (a.injective he); dsimp at h; omega))]
  simp

private theorem face_distinct {V : Type*} [DecidableEq V] {r q : ℕ} (hr : 0 < r)
    (a : Fin (r + q - 1) ↪ V) : Function.Injective (face a) := by
  have lower (i j : Fin q) (h : face a i = face a j) : j.val ≤ i.val := by
    let t : Fin (r + q - 1) := ⟨i.val, by have h := i.isLt; omega⟩
    have ht : a t ∈ face a i := Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (h ▸ ht)
    have eq : j.val + l.val = i.val := congrArg Fin.val (a.injective hl)
    omega
  exact fun i j h ↦ Fin.ext (Nat.le_antisymm (lower j i h.symm) (lower i j h))

private theorem gather {I V : Type*} [Fintype I] [DecidableEq V] {k : ℕ}
    (A B : I → Finset (Finset V)) (f : I → (Fin (2 * k) ↪ V))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (sep : ∀ i j, Disjoint (A i) (B j)) (eq : ∀ i, cycleCopy (f i) = A i ∪ B i) :
    HasCyclePartition k (Finset.univ.biUnion A ∪ Finset.univ.biUnion B) := by
  classical
  have h := cycle_partition_union Finset.univ (fun i ↦ A i ∪ B i) (fun i _ j _ ij ↦
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hA i j ij, sep i j⟩,
      Finset.disjoint_union_right.mpr ⟨(sep j i).symm, hB i j ij⟩⟩) (fun i _ ↦ by
        refine ⟨{f i}, ?_, ?_⟩
        · intro x hx y hy hxy
          exact False.elim (hxy ((Finset.mem_singleton.mp hx).trans
            (Finset.mem_singleton.mp hy).symm))
        · simpa using eq i)
  have he : (Finset.univ.biUnion fun i ↦ A i ∪ B i) =
      Finset.univ.biUnion A ∪ Finset.univ.biUnion B := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, exists_or]
  exact he ▸ h

/-- **Simultaneous link lifts at explicitly chosen centers.** Given simple link paths of
$r+1$ edges with $r>0$ in an inner set $U$ of a nonempty finite alphabet, attach to each
row a prescribed exterior vertex. The exterior fans must be pairwise edge-disjoint.
Choose a center pool $Y\subseteq U$. For every row more than
$(r+1)2^r(2(r+1)q+2B(r+1))$ centers in $Y$ off the word must extend all faces of the
half-interchanged word to edges of an inner reserve $G$. Assume the indexed opposite faces
through every $s$ of size at most $r$ number at most $2Bq^{r-|s|}$, with $B\ge r+1$ and
$q>0$. Then one can simultaneously choose centers in $Y$ and pairwise edge-disjoint
injective double cycles with exactly the specified exterior fans and the opposite faces
enlarged by the chosen centers. Their inner edge union lies in $G$ and satisfies the same
incidence bounds.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; explicit
opposite-center lifting)][glockJoosKuhnOsthus2020]. -/
public theorem simultaneous_lifts_with_centers {I : Type*} [Fintype I] {n r B q : ℕ} (hr : 0 < r)
    (hn : 0 < n) (hB : r + 1 ≤ B) (hq : 0 < q) (U Y : Finset (Fin n)) (hY : Y ⊆ U)
    (G : Finset (Finset (Fin n)))
    (hG : ∀ e ∈ G, e ⊆ U) (a b : I → (Fin (r + (r + 1) - 1) ↪ Fin n)) (x : I → Fin n)
    (ha : ∀ i j, a i j ∈ U) (hx : ∀ i, x i ∉ U) (hb : ∀ i j,
      b i j = a i ⟨if j.val < r then j.val + r else j.val - r, by
        have h := j.isLt; split_ifs <;> omega⟩) :
    let A := fun i ↦ (pathCopy r (r + 1) (a i)).image (insert (x i))
    let F := fun p : I × Fin (r + 1) ↦ Finset.univ.image fun j : Fin r ↦
      b p.1 ⟨p.2.val + j.val, by have h := p.2.isLt; have h' := j.isLt; omega⟩
    let L := fun i ↦ Y.filter fun z ↦ z ∉ Finset.univ.image (a i) ∧
      ∀ s ∈ pathCopy r (r + 1) (b i), insert z s ∈ G
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i, (r + 1) * 2 ^ r * (2 * (r + 1) * q + 2 * B * (r + 1)) < (L i).card) →
    (∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun p ↦ s ⊆ F p).card ≤ 2 * B * q ^ (r - s.card)) →
    ∃ (y : I → Fin n) (f : I → (Fin (2 * (r + 1)) ↪ Fin n)),
      let inner := fun i ↦ (pathCopy r (r + 1) (b i)).image (insert (y i))
      let E := Finset.univ.biUnion inner
      (∀ i, y i ∈ Y) ∧ (∀ i, cycleCopy (f i) = A i ∪ inner i) ∧
        (∀ i j, i ≠ j → Disjoint (cycleCopy (f i)) (cycleCopy (f j))) ∧ E ⊆ G ∧
        HasCyclePartition (r + 1) (Finset.univ.biUnion A ∪ E) ∧ ∀ s : Finset (Fin n), s.card ≤ r →
          (E.filter (s ⊆ ·)).card ≤ 2 * B * q ^ (r - s.card) := by
  classical
  intro A F L dis room initial
  have mem (i : I) (j : Fin (r + 1)) : F (i, j) ∈ pathCopy r (r + 1) (b i) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have fresh (i : I) (z : Fin n) (hz : z ∈ L i) (j : Fin (r + 1)) : z ∉ F (i, j) := by
    intro h
    obtain ⟨l, _, eq⟩ := Finset.mem_image.mp h
    apply (Finset.mem_filter.mp hz).2.1
    rw [← eq, hb]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨y, hy, unique, bound⟩ := place_opposite_fans hn hB hq F (fun p ↦ face_size (b p.1) p.2)
    (fun i ↦ face_distinct hr (b i)) L fresh room initial
  let w (p : I × Fin (r + 1)) := insert (y p.1) (F p)
  let fan (i : I) := Finset.univ.image (fun j : Fin (r + 1) ↦ w (i, j))
  have host (p : I × Fin (r + 1)) : w p ∈ G := (Finset.mem_filter.mp (hy p.1)).2.2 _ (mem p.1 p.2)
  have sub (i : I) : fan i ⊆ G := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact host (i, j)
  have one (i : I) : ∃ f : Fin (2 * (r + 1)) ↪ Fin n, cycleCopy f = A i ∪ fan i := by
    have yU := hY (Finset.mem_filter.mp (hy i)).1
    obtain ⟨b', f, word, edges⟩ := close_link_path hr (a i) (x i) (y i)
      (fun h ↦ hx i (h ▸ yU)) (fun j h ↦ hx i (h ▸ ha i j)) (fun j h ↦
        (Finset.mem_filter.mp (hy i)).2.1 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have same : b' = b i := Function.Embedding.ext fun j ↦ (word j).trans (hb i j).symm
    rw [same] at edges
    refine ⟨f, edges.trans (congrArg (A i ∪ ·) ?_)⟩
    exact Finset.image_image
  choose f eq using one
  have dj (i j : I) (hne : i ≠ j) : Disjoint (fan i) (fan j) := by
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    exact hne (congrArg Prod.fst (unique hv.symm))
  have sep (i j : I) : Disjoint (A i) (fan j) := Finset.disjoint_left.mpr fun e he h ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact hx i (hG _ (sub j h) (Finset.mem_insert_self _ _))
  have exactPart := gather A fan f dis dj sep eq
  have flat : Finset.univ.biUnion fan = Finset.univ.image w := by
    ext e
    simp only [fan, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, j, h⟩ ↦ ⟨(i, j), h⟩, fun ⟨p, h⟩ ↦ ⟨p.1, p.2, h⟩⟩
  have represented (i : I) : (pathCopy r (r + 1) (b i)).image (insert (y i)) = fan i :=
    Finset.image_image
  refine ⟨y, f, fun i ↦ (Finset.mem_filter.mp (hy i)).1, ?_, ?_, ?_⟩
  · intro i; exact (eq i).trans (congrArg (A i ∪ ·) (represented i).symm)
  · intro i j ne
    rw [eq, eq]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨dis i j ne, sep i j⟩,
      Finset.disjoint_union_right.mpr ⟨(sep j i).symm, dj i j ne⟩⟩
  simp only [represented]
  refine ⟨?_, exactPart, ?_⟩
  · intro e he
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp he
    exact sub i h
  · intro s hs
    rw [flat, Finset.filter_image, Finset.card_image_of_injective _ unique]
    exact bound s hs

end MathlibExt.Combinatorics.UniversalCycles
