/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeBoundaryMassPosIff

/-!
# Tests for positive boundary mass

Four-leaf histories exercise both finite epochs, positivity at and above the cutoff,
and zero mass outside it. A different first merger changes the cutoff at the first
boundary and becomes feasible at the second.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorems 1–3 (Eqs. 1–4), Corollaries 4–5, Eqs. 8–10, “An algorithm”,
Remark 6 and “Computing probabilities of unranked gene tree topologies” (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeBoundaryMassPosIff

open MathlibExt.Biology.PopulationGenetics.Coalescent Finset
open Domains.Biology.PopulationGenetics.RankedGeneTree

private def chain : RankedHistory 4 := fun _ =>
  ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩

private def delayed : RankedHistory 4 := fun i =>
  if i.val = 0 then
    ⟨{⟨0, by omega⟩, ⟨(1 - i.val) + 1, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩
  else chain i

private noncomputable def species : DatedTree 4 where
  history := chain
  age i := (i.val : ℝ) + 1
  increasing := by
    intro i j hij
    have h : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith
  nonneg i := by positivity

example : minimumLineages species chain 2 = 2 ∧
    minimumLineages species delayed 1 = 4 ∧
    minimumLineages species delayed 2 = 2 := by decide +kernel

example : 0 < boundaryMass species chain 2 2 :=
  (boundaryMass_pos_iff species chain (by decide) (by decide)).mpr (by decide +kernel)

example : 0 < boundaryMass species chain 2 3 :=
  (boundaryMass_pos_iff species chain (by decide) (by decide)).mpr (by decide +kernel)

example : 0 < boundaryMass species chain 2 4 :=
  (boundaryMass_pos_iff species chain (by decide) (by decide)).mpr (by decide +kernel)

example : ¬ 0 < boundaryMass species delayed 1 3 := by
  rw [boundaryMass_pos_iff species delayed (by decide) (by decide)]
  decide +kernel

example : 0 < boundaryMass species delayed 2 2 :=
  (boundaryMass_pos_iff species delayed (by decide) (by decide)).mpr (by decide +kernel)

private theorem mass_nonneg (G : RankedHistory 4) (r ℓ : ℕ) :
    0 ≤ boundaryMass species G r ℓ := by
  apply pathSum_nonneg
  · intro a
    split <;> norm_num
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take he)
    change 0 ≤ (((j.val + 1 : ℕ) : ℝ) + 1) - ((j.val : ℝ) + 1)
    norm_num

example : boundaryMass species chain 2 1 = 0 := by
  apply le_antisymm _ (mass_nonneg chain 2 1)
  apply le_of_not_gt
  rw [boundaryMass_pos_iff species chain (by decide) (by decide)]
  decide +kernel

example : boundaryMass species chain 2 5 = 0 := by
  apply le_antisymm _ (mass_nonneg chain 2 5)
  apply le_of_not_gt
  rw [boundaryMass_pos_iff species chain (by decide) (by decide)]
  decide +kernel

example : boundaryMass species delayed 1 3 = 0 := by
  apply le_antisymm _ (mass_nonneg delayed 1 3)
  apply le_of_not_gt
  rw [boundaryMass_pos_iff species delayed (by decide) (by decide)]
  decide +kernel

example : 0 < boundaryMass species chain 0 4 :=
  (boundaryMass_pos_iff species chain (by decide) (by decide)).mpr (by decide +kernel)

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeBoundaryMassPosIff
