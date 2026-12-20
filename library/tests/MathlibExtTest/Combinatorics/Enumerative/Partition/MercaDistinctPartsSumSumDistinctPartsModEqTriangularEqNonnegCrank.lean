/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank

open MetaMathlibExt

-- Independent partition enumeration as descending lists.
private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | fuel + 1, n + 1, bound =>
    (List.range (min (n + 1) bound)).flatMap fun i =>
      (parts fuel (n + 1 - (i + 1)) (i + 1)).map fun rest => (i + 1) :: rest

private def crankOf (xs : List ℕ) : ℤ :=
  let w := (xs.filter (· == 1)).length
  if w == 0 then (xs.headD 0 : ℤ)
  else ((xs.filter (fun x => decide (w < x))).length : ℤ) - (w : ℤ)

private def nonnegCrankCount (n : ℕ) : ℕ :=
  ((parts (n + 1) n n).filter fun xs => decide (0 ≤ crankOf xs)).length

private def residueSum (m r n : ℕ) : ℕ :=
  ((parts (n + 1) n n).map fun xs => (xs.eraseDups.filter fun x => x % m == r).sum).sum

private def signedTriangular (m r n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun j =>
    let t := j * (j + 1) / 2
    if t ≤ n then (-1 : ℤ) ^ j * (residueSum m r (n - t) : ℤ) else 0).sum

private def weightedCrank (m r n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun j =>
    let x := m * j + r
    if x ≤ n then (x : ℤ) * (nonnegCrankCount (n - x) : ℤ) else 0).sum

example : (List.range 9).map nonnegCrankCount = [1, 0, 1, 2, 3, 4, 6, 8, 12] := by
  decide +kernel

-- Both sides computed independently: triangular signed residue sums and crank-weighted sums.
example : signedTriangular 2 1 10 = 74 ∧ weightedCrank 2 1 10 = 74 := by decide +kernel
example : signedTriangular 3 2 10 = 52 ∧ weightedCrank 3 2 10 = 52 := by decide +kernel
example : signedTriangular 2 0 6 = 16 ∧ weightedCrank 2 0 6 = 16 := by decide +kernel

-- A direct client of the public identity, separately from the list enumeration.
example (n : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsModEq 2 1 (n - j * (j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 2 * j + 1 ≤ n),
          ((2 * j + 1 : ℕ) : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - (2 * j + 1)) =>
              0 ≤ partitionCrank μ).card : ℤ) :=
  sumDistinctPartsModEq_triangular_eq_nonnegCrank 2 1 n (by decide)

end MathlibExtTest.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank
