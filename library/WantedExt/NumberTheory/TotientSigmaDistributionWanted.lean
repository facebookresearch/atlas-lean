/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.PollackPomeranceSieve
public import MathlibExt.NumberTheory.TotientSigmaDistribution

namespace MetaMathlibExt

@[expose] public section

/-! # The distribution of `φ(σ(n))`

Statements from Dixit and Bhattacharjee on how often `φ(σ(n))` is large compared with `n`.
`log_k` is the `k`-fold iterated natural logarithm, written out with `Real.log`. Counts run
over positive integers `n ≤ x`, i.e. `n ∈ Finset.Icc 1 ⌊x⌋₊`. The paper's Lemma 2
(Siegel–Walfisz in prime-counting form) is stated in the namespace
`MathlibExt.NumberTheory.PrimeCounting.UniformPrimeCountingWanted` as
`uniform_prime_counting_arithmetic_progression`.
-/

open Filter Asymptotics

/-- **Integers whose sum of divisors is not divisible by $p$.** There is an absolute constant
$C > 0$ such that for every prime $p$ and every real $x \ge e^p$, the number of integers $n$ with
$1 \le n \le x$ for which $p$ does not divide the sum of divisors $\sigma(n)$ is at most
$C x (\log \log x / \log x)^{1/(p-1)}$.

Source: Anup B. Dixit and Saunak Bhattacharjee, *On the Distribution of φ(σ(n))*,
INTEGERS 24 (2024), Article A65, Lemma 3 (`integers-2024-A65-lem-3`). -/
public theorem_wanted card_not_dvd_sigma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ x : ℝ, Real.exp p ≤ x →
      ((((Finset.Icc 1 ⌊x⌋₊).filter fun n => ¬ p ∣ ArithmeticFunction.sigma 1 n).card : ℕ) :
          ℝ) ≤
        C * x * (Real.log (Real.log x) / Real.log x) ^ ((1 : ℝ) / ((p : ℝ) - 1))

end

end MetaMathlibExt
