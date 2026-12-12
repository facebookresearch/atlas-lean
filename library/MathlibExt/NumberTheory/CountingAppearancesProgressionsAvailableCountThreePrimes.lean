/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CountingAppearancesProgressions
import MathlibExt.NumberTheory.CountingAppearancesProgressionsAvailableCountDistinctPrimes

/-!
# Available integers for three distinct primes

For pairwise distinct primes `p`, `q`, `s` and any residues, the number of available integers
in `[1, p q s]` is the determinant of the `3 × 3` matrix with diagonal `p, q, s` and all other
entries `1` (`availableCount_three_primes`). It is the case `k = 3` of
`availableCount_distinct_primes`.

## References

* Florian Pausinger, *Counting Appearances of Integers in Sets of Arithmetic Progressions*,
  INTEGERS **26** (2026), Article A50, Lemma 6, p. 9.
  <https://math.colgate.edu/~integers/aa50/aa50.pdf>
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

/-- **Available integers for three distinct primes.** Let $p$, $q$, $s$ be pairwise distinct
primes and let $r_1, r_2, r_3$ be any natural numbers. Call an integer $n$ available if it satisfies
at most one of the congruences $n \equiv r_1 \pmod p$, $n \equiv r_2 \pmod q$ and
$n \equiv r_3 \pmod s$. Then the number of available integers $n$ with $1 \le n \le pqs$ equals
$A_3(p, q, s)$, the determinant of the $3 \times 3$ matrix with diagonal entries $p, q, s$ and all
other entries $1$.

Source: Florian Pausinger, "Counting Appearances of Integers in
Sets of Arithmetic Progressions", Lemma 6. -/
theorem availableCount_three_primes (p q s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (hpq : p ≠ q)
    (hps : p ≠ s) (hqs : q ≠ s) (r : Fin 3 → ℕ) :
    (availableCount ![p, q, s] r : ℤ) = onesDiagDet ![p, q, s] := by
  refine availableCount_distinct_primes 3 (by norm_num) ![p, q, s] ?_ ?_ r
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

end MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted
