/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.RecombinationScan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of the branch binomial scan

The examples cover an empty branch, both endpoints of the count law, equality at the
Bonferroni threshold, and two runs separated by one nonsignificant window.
-/

namespace DomainsTest.Biology.Phylogenetics.RecombinationScan

open Domains.Biology.Phylogenetics.RecombinationScan Set

example : (substitutionDensity (show 0 ≤ 0 by decide) : ℝ) = 0 := by
  norm_num [substitutionDensity]

example : binomialRecombinationScan (show 0 ≤ 20 by decide) 3 Fin.elim0 = ∅ := by
  ext B
  rw [mem_binomialRecombinationScan_iff]
  exact iff_of_false (fun h => Fin.elim0 h.1.some) (notMem_empty B)

example : windowPValue (show 2 ≤ 8 by decide) 2 0 = 1 := by
  rw [windowPValue_eq_upperTail, MathlibExt.Biology.CancerGenomics.DetectionPower.upperTail_zero]

example : (windowCountLaw (show 2 ≤ 8 by decide) 2).real (Ici 2) = 1 / 16 := by
  norm_num [windowCountLaw_real_Ici, windowPValue_eq_sum]

example : windowPValue (show 2 ≤ 8 by decide) 2 3 = 0 := by
  rw [windowPValue_eq_sum, Finset.Icc_eq_empty (by decide), Finset.sum_empty]

-- The observed count is one, with p-value 1/20, exactly the cutoff for a single test.
example : 0 ∉ significantWindows (show 1 ≤ 20 by decide) 1 (fun _ => ⟨1, by decide⟩) := by
  norm_num [mem_significantWindows_iff, windowCountLaw_real_Ici, windowPValue_eq_sum]

private def pairedCounts (i : Fin 5) : Icc 1 (min 5 3) :=
  ⟨if i = 2 then 1 else 2, by split <;> decide⟩

private theorem pairedCounts_significantWindows :
    significantWindows (show 5 ≤ 100 by decide) 3 pairedCounts = {i | i ≠ 2} := by
  ext i
  by_cases hi : i = 2 <;>
    norm_num [significantWindows, pairedCounts, hi, windowPValue_eq_sum,
      show Finset.Icc 1 3 = {1, 2, 3} by decide, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.sum_insert, Nat.choose]

example : binomialRecombinationScan (show 5 ≤ 100 by decide) 3 pairedCounts =
    {Iic 1, Ici 3} := by
  rw [binomialRecombinationScan, pairedCounts_significantWindows]
  have left (i : Fin 5) (hi : i ≤ 1) : ordConnectedComponent {j | j ≠ 2} i = Iic 1 := by
    ext j
    simp only [mem_ordConnectedComponent, subset_def, mem_uIcc, mem_ofPred_eq, mem_Iic]
    fin_cases i <;> revert j <;> first | decide | contradiction
  have right (i : Fin 5) (hi : 3 ≤ i) : ordConnectedComponent {j | j ≠ 2} i = Ici 3 := by
    ext j
    simp only [mem_ordConnectedComponent, subset_def, mem_uIcc, mem_ofPred_eq, mem_Ici]
    fin_cases i <;> revert j <;> first | decide | contradiction
  ext B
  constructor
  · rintro ⟨i, hi, rfl⟩
    change i ≠ 2 at hi
    rcases show i ≤ 1 ∨ 3 ≤ i by omega with hl | hr
    · exact Or.inl (left i hl)
    · exact Or.inr (right i hr)
  · rintro (rfl | h)
    · exact ⟨0, by decide, left 0 (by decide)⟩
    · rw [mem_singleton_iff] at h
      exact ⟨3, by decide, (right 3 (by decide)).trans h.symm⟩

end DomainsTest.Biology.Phylogenetics.RecombinationScan
