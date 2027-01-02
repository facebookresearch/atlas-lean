/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.EtaMultiplier
import Mathlib.Tactic

/-!
# Finite checks of eta multipliers

Starting with a representative of a right coset, multiply on the right
by one of the two generators or their inverses. Look for a representative
whose inverse brings the product into the subgroup and whose associated
eta phases cancel. These checks use only integers.
-/

namespace MathlibExt.PartitionCongruences.Eta

@[expose] public section

/-- The phase index of the matrix, after changing sign if necessary
so that the first nonzero entry of the bottom row is positive. -/
def weight (a b c d : ℤ) : ℤ :=
  if c < 0 ∨ c = 0 ∧ d < 0 then index (c.natAbs + 1) (-a) (-b) (-c) (-d)
  else index (c.natAbs + 1) a b c d

/-- The lower left entry must be divisible by the level. The index
difference, multiplied by the exponent `r`, must be divisible by 24.
At level eleven twice the index sum must also be divisible by 24. -/
def valid (N r a b c d : ℤ) : Bool :=
  if c % N != 0 then false else
    let i := weight a b c d
    let j := weight a (N * b) (c / N) d
    (r * (j - i)) % 24 == 0 && (N != 11 || (2 * (i + j)) % 24 == 0)

/-- Search the two families `S T^i` and `(1,0,pi,1)` for a right
factor, checking the product with its inverse using `valid`. -/
def edge (p N r : ℕ) (a b c d : ℤ) : Bool :=
  (List.range N).any (fun i ↦ valid N r (a * i - b) a (c * i - d) c) ||
  (List.range (N / p)).any (fun i ↦ valid N r (a - b * p * i) b (c - d * p * i) d)

/-- Check the four outgoing edges obtained by right multiplication by
`T`, `T⁻¹`, `S`, and `S⁻¹`, respectively. -/
def vertex (p N r : ℕ) (a b c d : ℤ) : Bool :=
  edge p N r a (a + b) c (c + d) && edge p N r a (b - a) c (d - c) &&
  edge p N r b (-a) d (-c) && edge p N r (-b) a (-d) c

/-- Check all representatives for the level `N` and exponent `r`, using
the two families indexed by `0 ≤ i < N` and `0 ≤ i < N/p`. -/
def table (p N r : ℕ) : Bool :=
  (List.range N).all (fun i ↦ vertex p N r 0 (-1) 1 i) &&
  (List.range (N / p)).all (fun i ↦ vertex p N r 1 0 (p * i : ℕ) 1)


/-- For each of 5, 7, and 11, the four edges at every representative
pass the multiplier test at the prime level with exponent 6, 4, and
12 respectively. -/
theorem prime_tables : table 5 5 6 = true ∧ table 7 7 4 = true ∧ table 11 11 12 = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
-- The kernel reduces four searches per representative, with a Euclidean recursion per hit.
/-- All four moves at all representatives pass the phase test for
the eta quotient of level 25 and exponent one. -/
theorem table25 : table 5 25 1 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
-- The kernel reduces four searches per representative, with a Euclidean recursion per hit.
/-- All four moves at all representatives pass the phase test for
the eta quotient of level 49 and exponent one. -/
theorem table49 : table 7 49 1 = true := by decide +kernel

set_option maxHeartbeats 2400000 in
-- The kernel reduces four searches per representative, with a Euclidean recursion per hit.
/-- All four moves at all representatives pass the phase test for
the eta quotient of level 121 and exponent one. -/
theorem table121 : table 11 121 1 = true := by decide +kernel

end
end MathlibExt.PartitionCongruences.Eta
