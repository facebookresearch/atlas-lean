/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.DegreeCounts
public import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# Counting ordered adjacent pairs and enlarging independent sets
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
  {s t : Finset V} {m k l : ℕ}

/-- For finite vertex sets `s` and `t`, if each vertex of `s` has at most `m` neighbors in `t`,
there are at most `s.card * m` ordered adjacent pairs from `s` to `t`, by `Finset.sum_product`
and `Finset.sum_le_card_nsmul`. -/
theorem count_le (h : ∀ x ∈ s, (t.filter (G.Adj x)).card ≤ m) :
    (Rel.interedges G.Adj s t).card ≤ s.card * m := by
  simpa only [Rel.interedges, Finset.card_filter, Finset.sum_product, smul_eq_mul] using
    Finset.sum_le_card_nsmul _ _ _ h

/-- There are no ordered adjacent pairs within a finite independent set. -/
theorem independent_count (h : G.IsIndepSet s) : (Rel.interedges G.Adj s s).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy, ha⟩ := Rel.mk_mem_interedges_iff.mp hxy
  exact h hx hy ha.ne ha

variable [DecidableEq V]

/-- For finite vertex sets `s ⊆ t` and `u`, split the ordered adjacent pairs from `t` to `u`
according to whether the first endpoint belongs to `s`, using `Finset.sum_product` and
`Finset.sum_sdiff`. -/
theorem partition_count (G : SimpleGraph V) [DecidableRel G.Adj] (u : Finset V) (h : s ⊆ t) :
    (Rel.interedges G.Adj (t \ s) u).card + (Rel.interedges G.Adj s u).card =
      (Rel.interedges G.Adj t u).card := by
  simp only [Rel.interedges, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_sdiff h

/-- For finite vertex sets `s ⊆ t`, if each vertex of `t` outside `s` has at most `m` neighbors
in `t`, restricting to `s` loses at most `2m` ordered adjacent pairs per removed vertex. -/
theorem deletion_count (h : s ⊆ t)
    (hd : ∀ x ∈ t \ s, (t.filter (G.Adj x)).card ≤ m) :
    (Rel.interedges G.Adj t t).card ≤
      (Rel.interedges G.Adj s s).card + 2 * (t \ s).card * m := by
  let _ := G.symm
  have he := partition_count G t h
  have he' := partition_count G s h
  rw [Rel.card_interedges_comm t s] at he'
  have hu := count_le hd
  have hl := Finset.card_le_card (Rel.interedges_mono (r := G.Adj)
    (Finset.Subset.refl (t \ s)) h)
  rw [Nat.mul_assoc]
  omega

/-- In a finite graph, the degree sum over `s` equals the number of ordered adjacent pairs from
`s` to `t` plus the number from `s` to the complement of `t`. -/
theorem split_degrees [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) :
    (Rel.interedges G.Adj s t).card + (Rel.interedges G.Adj s tᶜ).card =
      ∑ x ∈ s, G.degree x := by
  let _ := G.symm
  have h := partition_count G s (Finset.subset_univ t)
  rw [Rel.card_interedges_comm _ s, Rel.card_interedges_comm t s,
    Rel.card_interedges_comm Finset.univ s, add_comm] at h
  simp_rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simpa only [Finset.compl_eq_univ_sdiff, Rel.interedges, Finset.card_filter,
    Finset.sum_product] using h

omit [DecidableEq V] in
/-- Let `s` and `t` be disjoint finite vertex sets in a triangle-free graph of independence
number at most `k`, with `s` independent and `k < s.card + (l + 1)`. If every finite
triangle-free graph of independence number at most `l` has fewer than `m` vertices, then
`t.card` is less than `m` plus the number of edges from `s` to `t`. -/
theorem count_cut (ord : OrderBound l m) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1))
    (hs : G.IsIndepSet s) (hd : Disjoint s t) (hl : k < s.card + (l + 1)) :
    t.card < m + (Rel.interedges G.Adj s t).card := by
  classical
  let U := s.biUnion (fun x => t.filter (G.Adj x))
  have sub : U ⊆ t := by
    intro y hy
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hx).1
  have nonadj (x) (hx : x ∈ s) (y) (hy : y ∈ t \ U) : ¬ G.Adj x y := by
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    exact fun h => hn (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hy, h⟩⟩)
  have h := ord (G.induce (↑(t \ U) : Set V))
    ((G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn)
    (restrict_independence hi hs (hd.mono_right Finset.sdiff_subset) nonadj hl)
  change Fintype.card ↥(t \ U : Finset V) < m at h
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset sub] at h
  have hu : U.card ≤ (Rel.interedges G.Adj s t).card := by
    simpa only [U, Rel.interedges, Finset.card_filter, Finset.sum_product] using
      (Finset.card_biUnion_le (s := s) (t := fun x => t.filter (G.Adj x)))
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
