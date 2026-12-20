/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorOddPartitionPartsByParityGeneratingFunction

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

private def oddParts (n : ℕ) : ℕ :=
  ∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card

private def evenParts (n : ℕ) : ℕ :=
  ∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card), s.card

-- Up to size two, the nonempty all-odd partitions are one and two copies of the size-one part.
private lemma counts :
    oddParts 0 = 0 ∧ evenParts 0 = 0 ∧ oddParts 1 = 1 ∧ evenParts 1 = 0 ∧
      oddParts 2 = 0 ∧ evenParts 2 = 2 := by
  decide +kernel

private lemma coeff_two_mul (f : ℚ⟦X⟧) (a : ℕ → ℚ) :
    coeff 2 (f * PowerSeries.mk a) =
      coeff 0 f * a 2 + coeff 1 f * a 1 + coeff 2 f * a 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

example :
    let P : ℚ⟦X⟧ := ∏' m : ℕ, (1 - X ^ (2 * m + 1)) ^ (2 * m + 1)
    coeff 2 (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) *
      (1 - X ^ (2 * m + 1))⁻¹) = coeff 0 P * 2 + coeff 1 P := by
  have h := congrArg (coeff (R := ℚ) 2) nColor_oddPartitionParts_byParity_generatingFunction.1
  change _ = coeff 2 (_ * PowerSeries.mk fun n => (oddParts n : ℚ) + evenParts n) at h
  obtain ⟨ho0, he0, ho1, he1, ho2, he2⟩ := counts
  rw [coeff_two_mul] at h
  simpa [ho0, he0, ho1, he1, ho2, he2] using h

example :
    let P : ℚ⟦X⟧ := ∏' m : ℕ, (1 + X ^ (2 * m + 1)) ^ (2 * m + 1)
    coeff 2 (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) *
      (1 + X ^ (2 * m + 1))⁻¹) = coeff 0 P * (-2) + coeff 1 P := by
  have h := congrArg (coeff (R := ℚ) 2) nColor_oddPartitionParts_byParity_generatingFunction.2
  change _ = coeff 2 (_ * PowerSeries.mk fun n => (oddParts n : ℚ) - evenParts n) at h
  obtain ⟨ho0, he0, ho1, he1, ho2, he2⟩ := counts
  rw [coeff_two_mul] at h
  simpa [ho0, he0, ho1, he1, ho2, he2] using h
