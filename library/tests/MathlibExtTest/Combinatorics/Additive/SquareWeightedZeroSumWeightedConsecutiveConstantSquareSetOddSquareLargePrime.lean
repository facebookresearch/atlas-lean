/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLargePrime

/-!
# Tests for the square-weighted consecutive constant of odd squares

The theorem is applied to a fourth prime power, a higher even prime power, an
odd square with two prime factors, and a larger prime. Three explicit sequences
exercise the singleton, three-unit, and scaled nonunit block arguments.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 35.
-/

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLargePrime

open MetaMathlibExt

example : (weightedConsecutiveDefiningSet 2401 (squareSet 2401)).Nonempty ∧
    weightedConsecutiveConstant 2401 (squareSet 2401) = 5 :=
  weightedConsecutiveConstant_squareSet_oddSquare_largePrime 2401 7
    (by decide) (by decide) ⟨49, by decide⟩ (by decide) (by decide) (by decide)

example : (weightedConsecutiveDefiningSet 117649 (squareSet 117649)).Nonempty ∧
    weightedConsecutiveConstant 117649 (squareSet 117649) = 5 :=
  weightedConsecutiveConstant_squareSet_oddSquare_largePrime 117649 7
    (by decide) (by decide) ⟨343, by decide⟩ (by decide) (by decide) (by decide)

example : (weightedConsecutiveDefiningSet 21609 (squareSet 21609)).Nonempty ∧
    weightedConsecutiveConstant 21609 (squareSet 21609) = 5 :=
  weightedConsecutiveConstant_squareSet_oddSquare_largePrime 21609 7
    (by decide) (by decide) ⟨147, by decide⟩ (by decide) (by decide) (by decide)

example : (weightedConsecutiveDefiningSet 14641 (squareSet 14641)).Nonempty ∧
    weightedConsecutiveConstant 14641 (squareSet 14641) = 5 :=
  weightedConsecutiveConstant_squareSet_oddSquare_largePrime 14641 11
    (by decide) (by decide) ⟨121, by decide⟩ (by decide) (by decide) (by decide)

example : HasConsecutiveWeightedZeroSumSubseq (squareSet 2401)
      ![1, 49, 2, 7, 14] ∧
    HasConsecutiveWeightedZeroSumSubseq (squareSet 2401) ![1, 2, 3, 7, 14] ∧
    HasConsecutiveWeightedZeroSumSubseq (squareSet 2401) ![1, 7, 2, 14, 21] := by
  have h := weightedConsecutiveConstant_squareSet_oddSquare_largePrime 2401 7
    (by decide) (by decide) ⟨49, by decide⟩ (by decide) (by decide) (by decide)
  have hmin := Nat.sInf_mem h.1
  change weightedConsecutiveConstant 2401 (squareSet 2401) ∈
    weightedConsecutiveDefiningSet 2401 (squareSet 2401) at hmin
  rw [h.2] at hmin
  have hforce := (mem_weightedConsecutiveDefiningSet.mp hmin).2
  exact ⟨hforce _, hforce _, hforce _⟩

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLargePrime
