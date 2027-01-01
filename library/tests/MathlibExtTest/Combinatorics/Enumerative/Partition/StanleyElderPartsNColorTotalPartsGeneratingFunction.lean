/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorTotalPartsGeneratingFunction

open Finset PowerSeries MetaMathlibExt
open scoped PowerSeries.WithPiTopology

-- A palette with a larger cutoff gives the same multiplicity-weighted count at degree two:
-- two parts from the repeated one, and a single part in each of the two colors of size two.
open MetaMathlibExt.nColor_evenParts_generatingFunction in
example : coeff 2 (series (palette 3) (fun s => (s.card : ℚ))) = 4 := by
  rw [series, coeff_mk, bounded_stable (by decide : 2 ≤ 3), ← Nat.cast_sum]
  exact_mod_cast (show (∑ s ∈ nColorPartitions 2, s.card) = 4 by decide +kernel)

-- At degree four the signed total is negative, whereas the unsigned total counts all 26 parts.
example : (∑ s ∈ (nColorPartitions 4).filter (fun s => Odd s.card), s.card) = 10 ∧
    (∑ s ∈ (nColorPartitions 4).filter (fun s => Even s.card), s.card) = 16 := by
  decide +kernel

-- The empty partition contributes zero. At degree two both parity classes contribute two
-- parts, so they add in the first convolution and cancel entirely in the second.
example :
    let P : ℚ⟦X⟧ := ∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1)
    let Q : ℚ⟦X⟧ := ∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1)
    coeff 2 (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹) =
        4 * coeff 0 P + coeff 1 P ∧
      coeff 2 (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹) =
        coeff 1 Q := by
  have ho : ∀ n ∈ range 3, (∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card) = n :=
    by decide +kernel
  have he : ∀ n ∈ range 3, (∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card) =
      if n = 2 then 2 else 0 := by decide +kernel
  dsimp only
  rw [nColor_totalParts_generatingFunction.1, nColor_totalParts_generatingFunction.2]
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_mk, -Nat.cast_sum,
    ho 0 (by decide), ho 1 (by decide), ho 2 (by decide),
    he 0 (by decide), he 1 (by decide), he 2 (by decide), mul_comm]
