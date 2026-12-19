/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset

/-!
# Products of sums over the subsets of pairwise disjoint sets

For a finite family of pairwise disjoint finite sets `S b`, `b ∈ 𝒜`, a subset `E` of their union
is the same as a family of subsets `E ∩ S b ⊆ S b`. Hence a product over `b ∈ 𝒜` of sums over the
subsets of `S b` expands into a single sum over the subsets of the union
(`prod_sum_powerset_eq_sum_powerset_biUnion`):
$$\prod_{b \in 𝒜} \sum_{E \subseteq S_b} f_b(E) = \sum_{E \subseteq \bigcup_{b} S_b}
  \prod_{b \in 𝒜} f_b(E \cap S_b).$$
Compare `Finset.prod_add`, the expansion of `∏_{i ∈ s} (f i + g i)` over the subsets of `s`.
-/

@[expose] public section

namespace MathlibExt.Algebra.BigOperators.PowersetDisjointUnion

open Finset

variable {α β R : Type*} [DecidableEq α] [CommSemiring R]

/-- **Expanding a product of sums over subsets of disjoint sets.** Let `𝒜` be a finite set of
indices and `S b` a finite set for every `b ∈ 𝒜`, the sets `S b` being pairwise disjoint, and let
`f b E` be an element of a commutative semiring for every index `b` and finite set `E`. Then
`∏_{b ∈ 𝒜} ∑_{E ⊆ S b} f b E = ∑_{E ⊆ ⋃_{b ∈ 𝒜} S b} ∏_{b ∈ 𝒜} f b (E ∩ S b)`. -/
theorem prod_sum_powerset_eq_sum_powerset_biUnion (𝒜 : Finset β)
    (S : β → Finset α) (hS : (𝒜 : Set β).PairwiseDisjoint S) (f : β → Finset α → R) :
    ∏ b ∈ 𝒜, ∑ E ∈ (S b).powerset, f b E =
      ∑ E ∈ (𝒜.biUnion S).powerset, ∏ b ∈ 𝒜, f b (E ∩ S b) := by
  classical
  induction 𝒜 using Finset.induction_on with
  | empty => simp
  | insert a 𝒜 ha ih =>
    have hS' : (𝒜 : Set β).PairwiseDisjoint S := hS.subset (by simp)
    have hdisj : ∀ b ∈ 𝒜, Disjoint (S a) (S b) := fun b hb =>
      hS (by simp) (by simp [hb]) fun h => ha (h ▸ hb)
    have hU : Disjoint (S a) (𝒜.biUnion S) := (disjoint_biUnion_right _ _ _).2 hdisj
    rw [prod_insert ha, ih hS', sum_mul_sum, ← sum_product', biUnion_insert]
    refine sum_nbij' (fun z => z.1 ∪ z.2) (fun E => (E ∩ S a, E ∩ 𝒜.biUnion S)) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [mem_product, mem_powerset] at hz
      simp only [mem_powerset]
      exact union_subset_union hz.1 hz.2
    · intro E hE
      simp only [mem_powerset] at hE
      simp only [mem_product, mem_powerset]
      exact ⟨inter_subset_right, inter_subset_right⟩
    · intro z hz
      simp only [mem_product, mem_powerset] at hz
      have h1 : (z.1 ∪ z.2) ∩ S a = z.1 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hz.1,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hz.2 hU.symm), union_empty]
      have h2 : (z.1 ∪ z.2) ∩ 𝒜.biUnion S = z.2 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hz.2,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hz.1 hU), empty_union]
      exact Prod.ext h1 h2
    · intro E hE
      simp only [mem_powerset] at hE
      simp only
      rw [← inter_union_distrib_left]
      exact inter_eq_left.2 hE
    · intro z hz
      simp only [mem_product, mem_powerset] at hz
      have h1 : (z.1 ∪ z.2) ∩ S a = z.1 := by
        rw [union_inter_distrib_right, inter_eq_left.2 hz.1,
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hz.2 hU.symm), union_empty]
      rw [prod_insert ha, h1]
      congr 1
      refine prod_congr rfl fun b hb => ?_
      congr 1
      rw [union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hz.1 (hdisj b hb)), empty_union,
        inter_comm z.2]

end MathlibExt.Algebra.BigOperators.PowersetDisjointUnion
