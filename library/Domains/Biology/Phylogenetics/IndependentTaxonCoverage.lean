/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletion

/-! # Full subset coverage under independent taxon presence -/

@[expose] public section

namespace Domains.Biology.Phylogenetics

open Finset Domains.Biology.PopulationGenetics.TaxonDeletion

/-- Suppose a deletion mechanism, conditional on any gene tree, retains the exact set `Y`
with probability `p ^ |Y| * (1 - p) ^ (n - |Y|)`. If `p > 0`, then conditional on any gene
tree the probability of retaining every taxon of `B` is `p ^ |B| > 0`. In particular this
probability does not depend on the gene tree, and the full-subset-coverage requirement holds
for every subset-size bound. The formula includes the empty subset and allows `p = 1`.

Sources: Nute, Chou, Molloy and Warnow (2018), Results, “The i.i.d. Model” and “The Full Subset
Coverage Model”, https://doi.org/10.1186/s12864-018-4619-8; the exact marginal is derived here. -/
theorem iid_taxon_subset_coverage {n : ℕ} {p : ℝ} (hp : 0 < p) (D : Deletion n)
    (hD : ∀ G Y, D.prob G Y = p ^ Y.card * (1 - p) ^ (n - Y.card))
    (G : Finset (Finset (Fin n))) (B : Finset (Fin n)) :
    (∑ Y ∈ univ.filter (B ⊆ ·), D.prob G Y) = p ^ B.card ∧ 0 < p ^ B.card := by
  refine ⟨?_, pow_pos hp _⟩
  calc
    _ = ∑ U ∈ (univ \ B).powerset,
          p ^ B.card * (p ^ U.card * (1 - p) ^ ((univ \ B).card - U.card)) := by
      apply sum_bij' (fun Y _ => Y \ B) (fun U _ => B ∪ U)
      · intro Y _
        exact mem_powerset.mpr fun i hi => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
      · intro U _
        exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
      · intro Y hY
        exact union_sdiff_of_subset (mem_filter.mp hY).2
      · intro U hU
        have hsub := mem_powerset.mp hU
        ext i
        simp only [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, (mem_sdiff.mp (hsub h)).2⟩⟩
      · intro Y hY
        have h := card_sdiff_add_card_eq_card (mem_filter.mp hY).2
        have hB : B.card ≤ n := card_finset_fin_le _
        rw [hD, ← mul_assoc, ← pow_add, card_sdiff_of_subset (subset_univ B), card_univ,
          Fintype.card_fin, show B.card + (Y \ B).card = Y.card by omega,
          show n - B.card - (Y \ B).card = n - Y.card by omega]
    _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow]; simp

end Domains.Biology.Phylogenetics
