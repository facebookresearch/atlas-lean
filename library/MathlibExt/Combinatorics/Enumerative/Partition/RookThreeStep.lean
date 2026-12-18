/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RookDecomposition
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-step recurrence for max-rook partition counts

The generating function for partitions with max-rook number three gives an exact linear
three-step difference for sizes $n>9$. Extracting the earlier coefficients gives the
initial counts at sizes $10$, $11$ and $12$.

## References

* N. Guru Sharan, *Rook Decomposition of the Partition Function*, Journal of Integer
  Sequences 29 (2026), Article 26.2.6, pp. 1–24, Theorem 2, equation (13), p. 8.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Sharan/sharan2.pdf
* The proof of the three-step difference is extracted from the former `step` lemma in
  `MathlibExt.Combinatorics.Enumerative.Partition.RookPeriodicity`.
-/

namespace MetaMathlibExt

open PowerSeries

private noncomputable def rookThreeSeries : ℤ⟦X⟧ :=
  mk fun n => (maxRookPartitionCount 3 n : ℤ)

private noncomputable def rookThreeShift (k : ℕ) : ℤ⟦X⟧ :=
  X ^ k * mk (fun n : ℕ => (n : ℤ) + 1)

private theorem rookThree_sub_X_cube_mul :
    rookThreeSeries - X ^ 3 * rookThreeSeries =
      rookThreeShift 6 + 2 • rookThreeShift 7 + rookThreeShift 8 + 2 • rookThreeShift 9 -
        rookThreeShift 10 - rookThreeShift 12 - rookThreeShift 13 + rookThreeShift 14 := by
  let L := mk fun k : ℕ => (k : ℤ) + 1
  have hinv : L * (1 - X) ^ 2 = 1 := by
    simpa [L, add_comm] using mk_add_choose_mul_one_sub_pow_eq_one ℤ 1
  calc
    _ = (L * (1 - X) ^ 2) * (rookThreeSeries - X ^ 3 * rookThreeSeries) := by rw [hinv, one_mul]
    _ = L * ((1 - X) ^ 3 * (1 + X + X ^ 2) * rookThreeSeries) := by ring
    _ = _ := by
      rw [rookThreeSeries, maxRookPartitionCount_three_genFun]
      simp only [rookThreeShift, L, two_nsmul]
      ring

/-- **Three-step difference for $R_3(n)$.** Let $R_3(n)$ count the partitions of $n$ with
max-rook number $3$. For each natural number $n>9$, $R_3(n+3)-R_3(n)=4n-9$ in $\mathbb{Z}$. -/
public theorem maxRookPartitionCount_three_add_three (n : ℕ) (hn : 9 < n) :
    (maxRookPartitionCount 3 (n + 3) : ℤ) - maxRookPartitionCount 3 n = 4 * n - 9 := by
  -- At n = 10 the degree-14 term contributes zero, as the linear expression predicts.
  have hshift (k : ℕ) (hk : k ≤ 14) : coeff (n + 3) (rookThreeShift k) = (n : ℤ) + 4 - k := by
    simp only [rookThreeShift, coeff_X_pow_mul', coeff_mk]
    split <;> omega
  have h := congrArg (coeff (n + 3)) rookThree_sub_X_cube_mul
  simp (disch := decide) only [map_sub, map_add, coeff_X_pow_mul, rookThreeSeries, coeff_mk,
    hshift, two_nsmul] at h
  omega

/-- **Initial values for the three residue classes of $R_3(n)$.** The counts of partitions
with max-rook number $3$ at sizes $10$, $11$ and $12$ are $23$, $32$ and $43$, respectively. -/
public theorem maxRookPartitionCount_three_initial :
    (maxRookPartitionCount 3 10 : ℤ) = 23 ∧ (maxRookPartitionCount 3 11 : ℤ) = 32 ∧
      (maxRookPartitionCount 3 12 : ℤ) = 43 := by
  have c (n : ℕ) := congrArg (coeff n) rookThree_sub_X_cube_mul
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  have c6 := c 6
  have c7 := c 7
  have c8 := c 8
  have c9 := c 9
  have c10 := c 10
  have c11 := c 11
  have c12 := c 12
  norm_num only [map_sub, map_add, rookThreeShift, rookThreeSeries, two_nsmul,
    coeff_X_pow_mul', coeff_mk, ite_true, ite_false] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  omega

end MetaMathlibExt
