/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.RamseyTuranK4.DistanceGraph
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith

/-!
# Densifying a sampled distance graph

Only retained vertices on the same side can be adjacent there. Every reserved vertex is
complete to the opposite side. Extra vertices on the left allow an odd total order.
-/

open SimpleGraph Finset

namespace MathlibExt.GraphTheory.RamseyTuranK4

private abbrev V (m b : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin b
private abbrev left {m b : ℕ} (i : Fin m) : V m b := .inl (.inl i)
private abbrev right {m b : ℕ} (i : Fin m) : V m b := .inl (.inr i)

variable {m b h : ℕ} (p : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (μ : ℝ) (s t : Finset (Fin m))

private noncomputable def denseGraph : SimpleGraph (V m b) :=
  distanceGraph (Sum.elim (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (fun _ ↦ false))
    (Sum.elim (Sum.elim (fun i ↦ decide (i ∉ s)) (fun j ↦ decide (j ∉ t))) (fun _ ↦ true))
    (Sum.elim (Sum.elim (fun i ↦ (p i).val) (fun j ↦ (p j).val)) (fun _ ↦ 0)) μ

private theorem denseGraph_free (hm : 0 < μ) (hu : μ ≤ 1 / 4) :
    (denseGraph (b := b) p μ s t).CliqueFree 4 := by
  apply distanceGraph_cliqueFree _ hm hu
  rintro ((i | j) | k)
  · exact (mem_sphere_zero_iff_norm.mp (p i).property).le
  · exact (mem_sphere_zero_iff_norm.mp (p j).property).le
  · simp

variable {p μ s t} in
private theorem adj_cross {i j : Fin m} :
    (denseGraph (b := b) p μ s t).Adj (left i) (right j) ↔
      i ∉ s ∨ j ∉ t ∨ dist (p i) (p j) < √2 - μ := by
  simp [denseGraph, distanceGraph, left, right, Subtype.dist_eq]

open Classical in
private theorem denseGraph_edges : m ^ 2 +
    #(Rel.interedges (fun i j ↦ dist (p i) (p j) < √2 - μ) s t) ≤
      #(denseGraph (b := b) p μ s t).edgeFinset + #s * #t := by
  classical
  let B := Rel.interedges (fun i j ↦ dist (p i) (p j) < √2 - μ) s t
  let A := univ \ (s ×ˢ t)
  have hsub : B ⊆ s ×ˢ t := filter_subset _ _
  have hab : Disjoint A B := disjoint_sdiff_self_left.mono_right hsub
  have hcount : #(A ∪ B) ≤ #(denseGraph (b := b) p μ s t).edgeFinset := by
    apply card_le_card_of_injOn (fun z : Fin m × Fin m ↦ s(left z.1, right z.2))
    · rintro ⟨i, j⟩ hij
      rw [mem_coe, mem_edgeFinset, mem_edgeSet, adj_cross]
      rcases mem_union.mp hij with ha | hb
      · by_cases hi : i ∈ s
        · exact Or.inr (Or.inl fun hj ↦ (mem_sdiff.mp ha).2 (mem_product.mpr ⟨hi, hj⟩))
        · exact Or.inl hi
      · exact Or.inr (Or.inr (mem_filter.mp hb).2)
    · rintro ⟨i, j⟩ _ ⟨x, y⟩ _ he
      simpa [Sym2.eq_iff, left, right] using he
  rw [card_union_of_disjoint hab] at hcount
  have hA := card_sdiff_add_card_eq_card (s ×ˢ t).subset_univ
  change #A + #(s ×ˢ t) = _ at hA
  simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_fin] at hA
  change m ^ 2 + #B ≤ _
  rw [sq]
  omega

private theorem denseGraph_indep {k : ℕ} (hs : #s = k) (ht : #t = k) (hu : μ ≤ 1 / 4)
    {a : ℝ} (ha : ∀ T : Finset (Fin m), (∀ i ∈ T, ∀ j ∈ T, dist (p i) (p j) ≤ 2 - μ) → #T ≤ a)
    {I : Finset (V m b)} (hI : (denseGraph (b := b) p μ s t).IsIndepSet (I : Set (V m b))) :
    (#I : ℝ) ≤ 2 * a + (m - k : ℕ) + b := by
  classical
  let L := I.toLeft.toLeft
  let R := I.toLeft.toRight
  have memL {i} (hi : i ∈ L) : left i ∈ I := mem_toLeft.mp (mem_toLeft.mp hi)
  have memR {i} (hi : i ∈ R) : right i ∈ I := mem_toLeft.mp (mem_toRight.mp hi)
  have bound (W : Finset (Fin m)) (f : Fin m → V m b) (hf : ∀ i ∈ W, f i ∈ I)
      (hedge : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 2 - μ < dist (p i) (p j) →
        (denseGraph p μ s t).Adj (f i) (f j)) : (#W : ℝ) ≤ a := by
    apply ha
    intro i hi j hj
    by_contra! hd
    have hn : i ≠ j := by rintro rfl; simp only [dist_self] at hd; linarith
    have e := hedge i hi j hj hn hd
    exact hI (hf i hi) (hf j hj) e.ne e
  have hl : (#(L ∩ s) : ℝ) ≤ a := by
    apply bound _ left (fun _ hi ↦ memL (mem_inter.mp hi).1)
    intro i hi j hj hij hd
    simpa [denseGraph, distanceGraph, left, hij, (mem_inter.mp hi).2, (mem_inter.mp hj).2,
      Subtype.dist_eq] using hd
  have hr : (#(R ∩ t) : ℝ) ≤ a := by
    apply bound _ right (fun _ hi ↦ memR (mem_inter.mp hi).1)
    intro i hi j hj hij hd
    simpa [denseGraph, distanceGraph, right, hij, (mem_inter.mp hi).2, (mem_inter.mp hj).2,
      Subtype.dist_eq] using hd
  have hempty : L \ s = ∅ ∨ R \ t = ∅ := by
    by_contra! hn
    obtain ⟨i, hi⟩ := hn.1
    obtain ⟨j, hj⟩ := hn.2
    have e : (denseGraph (b := b) p μ s t).Adj (left i) (right j) :=
      adj_cross.mpr (.inl (mem_sdiff.mp hi).2)
    exact hI (memL (mem_sdiff.mp hi).1) (memR (mem_sdiff.mp hj).1) e.ne e
  have rem (U K : Finset (Fin m)) (hK : #K = k) : #(U \ K) ≤ m - k := by
    calc _ ≤ #(univ \ K) := card_le_card (sdiff_subset_sdiff U.subset_univ Subset.rfl)
         _ = _ := by simp [card_sdiff_of_subset K.subset_univ, hK]
  have hrem : #(L \ s) + #(R \ t) ≤ m - k := by
    rcases hempty with h | h
    · simpa [h] using rem R t ht
    · simpa [h] using rem L s hs
  have hcount : #I ≤ #(L ∩ s) + #(R ∩ t) + (m - k) + b := by
    have hLR : #L + #R = #I.toLeft := card_toLeft_add_card_toRight
    have hIb := card_toLeft_add_card_toRight (u := I)
    have hb : #I.toRight ≤ b := by simpa using card_le_univ I.toRight
    have hLs := card_sdiff_add_card_inter L s
    have hRt := card_sdiff_add_card_inter R t
    omega
  exact (Nat.cast_le (α := ℝ)).mpr hcount |>.trans (by push_cast; linarith)

open Classical in
/-- **Densified geometric graph.** Start with two copies of $m$ unit vectors in dimension $h$,
retain $k$ indices on each side, and reserve the rest together with $b$ extra vertices on the
left. Suppose $0<\mu\le1/4$ and every sublist of diameter at most $2-\mu$ has size at most $a$.
There is a four-clique-free graph on $2m+b$ vertices with independence number at most
$2a+m-k+b$ and at least $m^2-k^2$ edges plus the number of retained cross pairs at distance
less than $\sqrt2-\mu$. -/
public theorem exists_densified_graph {k : ℕ} (hs : #s = k) (ht : #t = k) (hm : 0 < μ)
    (hu : μ ≤ 1 / 4) {a : ℝ}
    (ha : ∀ T : Finset (Fin m), (∀ i ∈ T, ∀ j ∈ T, dist (p i) (p j) ≤ 2 - μ) → #T ≤ a) :
    ∃ G : SimpleGraph (Fin (2 * m + b)), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ 2 * a + (m - k : ℕ) + b ∧
      m ^ 2 + #(Rel.interedges (fun i j ↦ dist (p i) (p j) < √2 - μ) s t) ≤
        #G.edgeFinset + k ^ 2 := by
  classical
  let H := denseGraph (b := b) p μ s t
  have hV : Fintype.card (V m b) = 2 * m + b := by simp [V, two_mul]
  let G := H.overFin hV
  let e : G ≃g H := (H.overFinIso hV).symm
  refine ⟨G, (denseGraph_free p μ s t hm hu).comap e.isContained, ?_, ?_⟩
  · obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
    have hind : H.IsIndepSet (I.map e.toEquiv.toEmbedding) := by
      rw [coe_map]
      rintro _ ⟨i, h₁, rfl⟩ _ ⟨j, h₂, rfl⟩ hn he
      exact hi.isIndepSet h₁ h₂ (fun hi' ↦ hn (congrArg e hi')) (e.map_rel_iff.mp he)
    simpa [hi.card_eq] using denseGraph_indep p μ s t hs ht hu ha hind
  · rw [e.card_edgeFinset_eq, sq k]
    simpa only [ht, hs] using denseGraph_edges (b := b) p μ s t

end MathlibExt.GraphTheory.RamseyTuranK4
