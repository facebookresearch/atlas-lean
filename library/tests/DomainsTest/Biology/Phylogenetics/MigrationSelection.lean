/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MigrationSelection

/-!
# Tests for switching migration edges

On three sites delete the pair `{0,2}`. Check both directions, a retained pair with
unequal site weights, and the diagonal after the deletion. On two sites check that the
minimum connected edge count is the only possible one.
-/

namespace DomainsTest.Biology.Phylogenetics.MigrationSelection

open Cslib.Bioinformatics.Phylogenetics.CircularSplits (TaxonPair distance)
open Domains.Biology.Phylogenetics.MigrationSelection
open MathlibExt.Biology.Phylogenetics.SubstitutionModels (gtrRate)
open WantedExt.Biology.PhylogeographicDiffusionWanted (rateGraph)

private def path : Set (TaxonPair 3) := {e | e.val.2.val = e.val.1.val + 1}

private noncomputable def freq (a : Fin 3) : ℝ := (a.val + 1 : ℝ) / 6

private noncomputable def Q := migrationGenerator path (fun _ => 3) freq 2

example : Q 0 2 = 0 ∧ Q 2 0 = 0 ∧ Q 0 1 = 2 ∧ Q 1 0 = 1 ∧ Q 0 0 = -2 := by
  norm_num [Q, migrationGenerator, gtrRate, distance, path, Set.indicator, freq,
    Fin.sum_univ_succ, Finset.sum_erase_eq_sub]

example : ¬(rateGraph Q).Adj 0 2 := by
  have h := rateGraph_migrationGenerator_adj path (θ := fun _ => 3) (π := freq) (μ := 2)
    (fun _ => by norm_num) (fun i => by unfold freq; positivity) (by norm_num)
    ⟨(0, 2), by decide⟩
  exact fun h02 => (by decide : (2 : Fin 3).val ≠ (0 : Fin 3).val + 1) (h.mp h02)

-- With two sites every connected configuration has exactly one edge.
example (δ : Set (TaxonPair 2)) (h :
    (rateGraph (migrationGenerator δ (fun _ => 1) (fun _ => 1 / 2) 1)).Connected) :
    δ.ncard = 1 := by
  obtain ⟨b, hb⟩ := h.preconnected.exists_adj_of_nontrivial 0
  have hb1 : b = 1 := by
    have := hb.ne
    omega
  subst b
  let e : TaxonPair 2 := ⟨(0, 1), by decide⟩
  have he : e ∈ δ := (rateGraph_migrationGenerator_adj δ (θ := fun _ => 1)
    (π := fun _ => 1 / 2) (μ := 1) (fun _ => one_pos) (fun _ => by norm_num) one_pos e).mp hb
  have hδ : δ = {e} := by
    ext f
    have hf : f = e := (by decide : ∀ i j : TaxonPair 2, i = j) f e
    simp [hf, he]
  simp [hδ]

end DomainsTest.Biology.Phylogenetics.MigrationSelection
