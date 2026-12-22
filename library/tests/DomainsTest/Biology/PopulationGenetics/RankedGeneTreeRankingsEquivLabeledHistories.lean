/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankingsEquivLabeledHistories

/-!
# Tests for rankings and labeled histories

`balancedFour_count` is a private check of a balanced four-leaf topology with two merger orders.
`rankings_product` derives the binary hierarchy count from the equivalence.
`realizes_extension` checks that every linear extension is realized with its prescribed
creation indices.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeRankingsEquivLabeledHistories

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
open Finset

private def balancedFour : RankedHistory 4 := fun i =>
  if hi : i.val = 1 then
    ⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, by simp [Fin.ext_iff]⟩
  else
    ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, by simp [Fin.ext_iff]⟩

private theorem balancedFour_count : #(labeledHistories (topology balancedFour)) = 2 := by
  obtain ⟨e, _⟩ := rankings_equiv_labeledHistories balancedFour (by decide)
  have hc : #(rankings 4 (topology balancedFour)) = 2 := by decide
  calc
    _ = #(rankings 4 (topology balancedFour)) := by
      simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm
    _ = 2 := hc

theorem rankings_product {n : ℕ} (G : RankedHistory n) (hn : 2 ≤ n) :
    #(rankings n (topology G)) *
      ∏ B ∈ (topology G).filter (fun B => 1 < B.card), (B.card - 1) = (n - 1).factorial := by
  obtain ⟨e, _⟩ := rankings_equiv_labeledHistories G hn
  exact card_rankings_mul_of_equiv G hn e

theorem realizes_extension {n : ℕ} (G : RankedHistory n) (hn : 2 ≤ n)
    (f : ↥(labeledHistories (topology G))) :
    ∃ h : rankings n (topology G), ∀ B,
      B.val ∈ blocksAfter h.val ((f.val B).val + 1) ∧
        B.val ∉ blocksAfter h.val (f.val B).val := by
  obtain ⟨e, he⟩ := rankings_equiv_labeledHistories G hn
  refine ⟨e.symm f, ?_⟩
  simpa only [Equiv.apply_symm_apply] using he (e.symm f)

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeRankingsEquivLabeledHistories
