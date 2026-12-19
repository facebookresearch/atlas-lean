/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomPermutationExtremeDisplacements
import Mathlib.Tactic.NormNum

/-! # Census of opposite-corner hits for six, seven and eight labels -/

open Finset MathlibExt.Probability.RandomPermutationExtremeDisplacements

namespace MathlibExtTest.Probability.RandomPermutationExtremeDisplacements

-- Entry S after i rows counts all assignments of those rows to exactly the columns of S.
-- Remove the column chosen in row i to read the previous entry. The two hit counts are
-- packed in base 65536: each cell, even at the last step, counts at most 8! assignments.
private def offset (n k l i j : ℕ) :=
  16 * ((if n - (i + 1) + j < k then l + 1 else 0) + (if i + (n - (j + 1)) < l then 1 else 0))

example {n : ℕ} (k l : ℕ) (i j : Fin n) : offset n k l i j =
    16 * ((if (i, j) ∈ corner n k true then l + 1 else 0) +
      (if (i, j) ∈ corner n l false then 1 else 0)) := by
  simp [offset, corner, Fin.val_rev]

-- One natural number stores all subset entries in consecutive width-bit blocks. The low
-- mask selects exactly the subsets not containing j. Adding column j shifts those blocks
-- ahead by 2^j slots; the shorter shift records the new dot's two hit indicators.
private def census (n k l : ℕ) :=
  let width := 16 * (k + 1) * (l + 1)
  let slots := 2 ^ n
  let ones := (1 <<< (width * slots)) - 1
  let step (a i : ℕ) := (List.range n).foldl (fun v j ↦
    let skip := width * 2 ^ j
    let low := ones / ((1 <<< skip) + 1)
    v + ((a &&& low) <<< (skip + offset n k l i j))) 0
  (List.range n).foldl step 1 >>> (width * (slots - 1))

private def pack (counts : List ℕ) := counts.foldr (fun c acc ↦ c + 65536 * acc) 0

-- Rows are numbers of downward hits, columns numbers of upward hits, both starting at zero.
example : census 6 2 3 = pack [115, 215, 53, 1, 46, 176, 86, 4, 1, 11, 11, 1] := by
  decide +kernel

example : census 7 3 3 = pack [675, 751, 109, 1, 751, 1521, 429, 11,
    109, 429, 219, 11, 1, 11, 11, 1] := by decide +kernel

example : census 8 3 4 = pack [3451, 7976, 3336, 236, 1, 2471, 9946, 7146, 946, 11,
    221, 1756, 2196, 496, 11, 1, 26, 66, 26, 1] := by decide +kernel

-- Actual permutations, including one whose two gaps both vanish.
example : deficit (Equiv.refl (Fin 8)) true = 7 ∧ deficit (Fin.revPerm (n := 8)) false = 0 ∧
    hits (Fin.revPerm (n := 8)) 3 true = 2 ∧ hits (Fin.revPerm (n := 8)) 4 false = 2 := by
  decide +kernel

-- Compute a second way, from the public finite laws rather than the census recurrence.
private lemma joint_formula {n k l : ℕ} (h : k + l ≤ n) :
    probability n (fun σ ↦ k ≤ deficit σ true ∧ l ≤ deficit σ false) =
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * Nat.stirlingSecond (l + 1) (l + 1 - j) *
        (((n - j - k : ℕ) : ℝ) ^ k * (n - j - k).factorial)) / n.factorial := by
  rw [two_corners h]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [staircase_rooks (by omega : l ≤ n) (mem_range_succ_iff.mp hj)]

example : probability 6 (fun σ ↦ 2 ≤ deficit σ true ∧ 3 ≤ deficit σ false) = 115 / 720 := by
  rw [joint_formula (by decide)]
  norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial]

example : probability 7 (fun σ ↦ 3 ≤ deficit σ true ∧ 3 ≤ deficit σ false) = 675 / 5040 := by
  rw [joint_formula (by decide)]
  norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial]

example : probability 8 (fun σ ↦ 3 ≤ deficit σ true ∧ 4 ≤ deficit σ false) = 3451 / 40320 := by
  rw [joint_formula (by decide)]
  norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial]

example : (∑ σ : Equiv.Perm (Fin 8), (hits σ 3 true).choose 2 * (hits σ 4 false).choose 2) =
    4200 := by
  rw [mixed_hits (by decide), staircase_rooks (by decide) (by decide),
    staircase_rooks (by decide) (by decide)]
  decide +kernel

-- This is the finite joint survival minus the product of the two finite marginal survivals.
example : probability 8 (fun σ ↦ 3 ≤ deficit σ true ∧ 4 ≤ deficit σ false) -
    probability 8 (fun σ ↦ 3 ≤ deficit σ true) * probability 8 (fun σ ↦ 4 ≤ deficit σ false) =
      2719 / 94080 := by
  rw [joint_formula (by decide), one_corner (by decide) true, one_corner (by decide) false]
  norm_num [sum_range_succ, Nat.stirlingSecond, Nat.factorial, Nat.descFactorial_succ]

end MathlibExtTest.Probability.RandomPermutationExtremeDisplacements
