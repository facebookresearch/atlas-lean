/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijn
public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import MathlibExt.NumberTheory.BurgessPolyaVinogradovReSumDivPrimesCpowLe
public import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
public import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

/-!
# Explicit prime-sum and mean-value estimates from Bordignon--Francis

Statement-only targets from Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to
the Burgess Bound via Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66. The statement texts
were checked against the preprint arXiv:2007.08119v1, whose numbering is shifted (Lemma 2.1,
Lemma 3.1, Propositions 4.4 and 4.5, Lemmas 4.7, 4.9 and 4.10).
-/

open Real

namespace MetaMathlibExt

@[expose] public section

/-- **Mertens' second theorem with the Rosser–Schoenfeld error term.** Let $M$ be the
Meissel–Mertens constant. Then $0.2614 \le M < 0.2615$, and for every real $x > 1$,
$\left|\sum_{p \le x} 1/p - \log \log x - M\right| \le 1/(\log x)^2$, where the sum runs over the
primes $p \le x$.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Proposition 1
(`integers-2024-A66-prop-1`). -/
public theorem_wanted abs_sum_inv_primes_sub_meisselMertensConstant_le :
    0.2614 ≤ meisselMertensConstant ∧ meisselMertensConstant < 0.2615 ∧ ∀ x : ℝ, 1 < x →
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - log (log x) -
          meisselMertensConstant| ≤ 1 / log x ^ 2

/-- **Two-sided explicit Mertens bound.** For every real $x \ge 2$,
$\log \log x + 0.2614 \le \sum_{p \le x} 1/p \le \log \log x + 0.8666$, where the sum runs over
the primes $p \le x$.

Source: Matteo Bordignon and Forrest J. Francis, *Explicit Improvements to the Burgess Bound via
Pólya--Vinogradov*, INTEGERS 24 (2024), Article A66, Proposition 2
(`integers-2024-A66-prop-2`). -/
public theorem_wanted log_log_add_le_sum_inv_primes_le {x : ℝ} (hx : 2 ≤ x) :
    log (log x) + 0.2614 ≤ ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤ log (log x) + 0.8666

end

end MetaMathlibExt
