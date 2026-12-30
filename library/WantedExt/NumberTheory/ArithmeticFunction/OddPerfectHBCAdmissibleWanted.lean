/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCCalibrating
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCFirstElementBounds
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCHalfPrimeProductBounds
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectDickson
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectMinFac
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSteuerwald
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectHBCAdmissible
public import MathlibExt.NumberTheory.ArithmeticFunction.HBCThreeQuarterProductBound

namespace MetaMathlibExt

@[expose] public section

/-- **Sylvester's bound on the number of prime divisors of an odd perfect number.** Every odd
perfect number has at least five distinct prime divisors.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (ii) (`integers-2024-A114-lem-1`). -/
public theorem_wanted oddPerfect_five_le_card_primeFactors (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) : 5 ≤ N.primeFactors.card

/-- **Nielsen's bound on the number of prime divisors of an odd perfect number.** Every odd perfect
number $N$ has at least ten distinct prime divisors, and at least twelve if $3$ does not divide $N$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (vii) (`integers-2024-A114-lem-1`). -/
public theorem_wanted oddPerfect_ten_le_card_primeFactors (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) :
    10 ≤ N.primeFactors.card ∧ (¬ 3 ∣ N → 12 ≤ N.primeFactors.card)

/-- **Zelinsky's bound on the smallest prime divisor of an odd perfect number.** If $N$ is an odd
perfect number with $m$ distinct prime divisors, then the smallest prime divisor $p$ of $N$
satisfies $p < (m - 1)/2$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (viii) (`integers-2024-A114-lem-1`). -/
public theorem_wanted oddPerfect_minFac_lt_card_sub_one_div_two (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) :
    (N.minFac : ℚ) < ((N.primeFactors.card : ℚ) - 1) / 2

/-- **Ochem–Rao lower bound for odd perfect numbers.** Every odd perfect number exceeds $10^{1500}$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (ix) (`integers-2024-A114-lem-1`). -/
public theorem_wanted ten_pow_fifteen_hundred_lt_of_oddPerfect (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) : 10 ^ 1500 < N

/-- **Goto–Ohno–Iannucci bounds on the largest prime divisors of an odd perfect number.** If $N$ is
an odd perfect number, then $N$ has three distinct prime divisors $p$, $q$, $r$ with
$p \ge 10^8$, $q \ge 10^4$ and $r \ge 100$. Equivalently, the largest, second largest and third
largest prime divisors of $N$ are at least $10^8$, $10^4$ and $100$ respectively.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (x) (`integers-2024-A114-lem-1`). -/
public theorem_wanted oddPerfect_exists_three_large_prime_divisors (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) :
    ∃ p ∈ N.primeFactors, ∃ q ∈ N.primeFactors, ∃ r ∈ N.primeFactors,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ 10 ^ 8 ≤ p ∧ 10 ^ 4 ≤ q ∧ 100 ≤ r

end

end MetaMathlibExt
