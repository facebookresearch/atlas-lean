/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.CarmichaelNumber
public import MathlibExt.Combinatorics.Additive.ZeroSumSubsequenceCount
public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaRange

/-!
# Carmichael numbers with a prime number of prime factors

Statements from Thomas Wright, *Carmichael Numbers with a Prime Number of Prime Factors*,
INTEGERS 24 (2024), Article A97 (arXiv:2206.07254). Heath-Brown's conjecture (Conjecture 3 of the
paper: the least prime `≡ c (mod d)`, `gcd(c, d) = 1`, is `≪ d log² d`) enters Theorem 1 as a
hypothesis.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Linnik's theorem with exponent 5.2 (Xylouris).** There is a real constant $C$ such that for
every natural number $d \ge 1$ and every natural number $c$ coprime to $d$, there is a prime
$p \equiv c \pmod{d}$ with $p \le C d^{5.2}$.

Source: Thomas Wright, *Carmichael Numbers with a Prime Number of Prime Factors*, INTEGERS 24
(2024), Article A97, Theorem 4 (`integers-2024-A97-thm-4`), quoting Xylouris. -/
public theorem_wanted exists_prime_modEq_le_rpow_five_point_two :
    ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ c : ℕ, Nat.Coprime c d →
      ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD d] ∧ (p : ℝ) ≤ C * (d : ℝ) ^ (5.2 : ℝ)

end

end MetaMathlibExt
