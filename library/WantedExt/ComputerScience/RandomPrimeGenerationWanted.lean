/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.NumberTheory.RandomPrimeGeneration

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.RandomPrimeGeneration

open scoped ENNReal

/-- **Random prime generation with the Miller–Rabin test.** On unary input $1^n$ with $n \ge 2$,
the generator draws at most $3n^2$ independent uniform odd $n$-bit candidates, runs the
Miller–Rabin test on each candidate $p$ with $n$ independent uniform bases in $1, \dots, p - 1$,
and returns the first candidate that passes, or no number when none passes. For $n = 0$ it
makes no draws. For $n = 1$ the only one-bit odd integer, $1$, has no admissible base; the
generator is extended to this input by using $2$ instead. It satisfies the following.

- For every $n$, it returns a composite number with probability at most $3n^2 4^{-n}$, and
  $3n^2 4^{-n} \le 3n^2 2^{-n}$. Every candidate is at least $2$, so a returned number is
  composite exactly when it is not prime.
- There is $n_0$ such that for every $n \ge n_0$ at least a $1/(3n)$ fraction of the integers
  in $[2^{n-1}, 2^n)$ are prime and the generator returns no number with probability at most
  $e^{-n}$.
- It runs in polynomial time: there are natural numbers $c$ and $k$ such that for every $n$,
  every run has operation charge and schoolbook charge at most $c(n+1)^k$.

Generating RSA moduli as products of the outputs of two independent runs inherits these bounds.
The two runs give the pair $(p, q)$ of their outputs when both return a number, and the modulus
is then $pq$; the two outputs may be equal. For every $n$, the runs give a pair with $p$ or $q$
composite with probability at most $3n^2 4^{-n}$; for every $n \ge n_0$, they give no modulus
with probability at most $e^{-n}$; and for every $n$, every pair of runs has operation
charge and schoolbook charge at most $c(n+1)^k$.

The operation charge of a run counts the Miller–Rabin modular multiplications and $n + 1$
sampling primitives for each candidate tested; that of two runs is the sum of theirs, plus one
multiplication when both return a number. The schoolbook charge prices each counted primitive
at $(n+1)^2$ and adds $(n+1)^4$ for each allowed candidate: it is $(n+1)^2 (T + 3n^2 (n+1)^2)$
for one run and $(n+1)^2 (T + 6n^2 (n+1)^2)$ for two, where $T$ is their operation charge.

Sources: [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed. (not read;
unverified)][katz2020modern]; D. E. Knuth, *The Art of Computer Programming*, vol. 2,
*Seminumerical Algorithms*, 3rd ed., Addison-Wesley, 1997 (not read; unverified). -/
theorem_wanted randomPrimeGeneration_bounds :
    (∀ n : ℕ,
      let ε := (3 : ℝ≥0∞) * n ^ 2 * ((4 : ℝ≥0∞)⁻¹) ^ n
      (generate n (3 * n ^ 2)).toOuterMeasure {r | ∃ p, r.ret = some p ∧ ¬ p.Prime} ≤ ε ∧
      ε ≤ (3 : ℝ≥0∞) * n ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ n ∧
      (rsaFactors n).toOuterMeasure {r | ∃ p q, r.ret = some (p, q) ∧
        (¬ p.Prime ∨ ¬ q.Prime)} ≤ ε) ∧
    (∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      let δ := ENNReal.ofReal (Real.exp (-(n : ℝ)))
      (1 : ℝ) / (3 * n) ≤
        ((bitInterval n).filter Nat.Prime).card / ((bitInterval n).card : ℝ) ∧
      (generate n (3 * n ^ 2)).toOuterMeasure {r | r.ret = none} ≤ δ ∧
      (rsaModulus n).toOuterMeasure {m | m = none} ≤ δ) ∧
    ∃ c k : ℕ, ∀ n : ℕ,
      (∀ r ∈ (generate n (3 * n ^ 2)).support,
        r.time ≤ c * (n + 1) ^ k ∧ schoolbookCharge n (3 * n ^ 2) r.time ≤ c * (n + 1) ^ k) ∧
      (∀ r ∈ (rsaFactors n).support,
        r.time ≤ c * (n + 1) ^ k ∧ schoolbookCharge n (6 * n ^ 2) r.time ≤ c * (n + 1) ^ k)

end Cslib.Algorithms.Lean.RandomPrimeGeneration

end
