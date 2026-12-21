/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSmallCases
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSumRecurrences
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSumStirling
public import MathlibExt.Combinatorics.Enumerative.HyperLucasRecurrence
public import MathlibExt.Combinatorics.Enumerative.Hypersequence
public import MathlibExt.Combinatorics.Enumerative.HypersequenceAbelSummation
public import MathlibExt.Combinatorics.Enumerative.HypersequenceBinomial
public import MathlibExt.Combinatorics.Enumerative.HypersequenceLucasClosedForm
public import MathlibExt.Combinatorics.Enumerative.HypersequenceRecurrence
public import MathlibExt.Combinatorics.Enumerative.HypersequenceWeightedSums
public import MathlibExt.Combinatorics.Enumerative.PowerSumRisingStirling
public import MathlibExt.Combinatorics.Enumerative.RingChooseSub
public import MathlibExt.Combinatorics.Enumerative.SuccPowStirlingSecond
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.HyperFibonacciBinomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Sequences.LogConcaveConvolution
public import MathlibExt.NumberTheory.HyperLeonardo
public import MathlibExt.NumberTheory.HyperLeonardoHyperLeonardoConvex
public import MathlibExt.NumberTheory.HyperLeonardoHyperFibonacci
public import MathlibExt.NumberTheory.HyperLeonardoLogConcave
public import MathlibExt.NumberTheory.HyperLeonardoSmallOrderRecurrences
public import MathlibExt.NumberTheory.LeonardoLogBalanced
public import MathlibExt.NumberTheory.LeonardoPointwiseLogBehavior
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MathlibExt.NumberTheory.GenLeonardo
public import MathlibExt.NumberTheory.LeonardoPAuxiliaryRelation
public import MathlibExt.NumberTheory.LeonardoPAuxiliaryConvolution
public import MathlibExt.NumberTheory.LeonardoPAuxiliarySums
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPFibonacciSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import MathlibExt.NumberTheory.LeonardoPLeonardoPKHonsberger
public import MathlibExt.NumberTheory.LeonardoPStrideSum
public import MathlibExt.NumberTheory.GenLeonardoGenLeonardoBinomialAlternating
public import MathlibExt.NumberTheory.GenLeonardoEqLeonardoPKOne
public import MathlibExt.NumberTheory.GenLeonardoRecurrence
public import MathlibExt.NumberTheory.GenLeonardoEvenBinomial
public import MathlibExt.NumberTheory.GenLeonardoGenLeonardoBinomialSteps
public import MathlibExt.Combinatorics.Enumerative.HyperFibonacciRecurrence

/-!
# Hypersequences of an arbitrary sequence and their weighted sums (Parisse)

Statements from Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their
Weighted Sums*, INTEGERS 24 (2024), Article A70.

Conventions. The hypersequence `a^{(r)}_n` is `hypersequence a r n`; the Lucas numbers
are `lucasNumber` and the hyperlucas numbers are `hypersequence lucasNumber`. The paper's
sequences are complex; general statements use `ℂ`. `p_{ℓ,m}(x, y)` is
`alternatingBinomialPowerSum ℓ m x y`, and `c_{ℓ,m}(n) = p_{ℓ,m}(1, n + 1)`. `S(j, m)` is
`Nat.stirlingSecond`. The weighted sums `t^{(r)}_ℓ(n) = ∑_{k=0}^{n} k^ℓ a^{(r)}_k` are written
out (with `0^0 = 1`, as in the paper). Binomial coefficients `C(x, k)` with a possibly negative
upper argument are `Ring.choose` over `ℤ`.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **Derivative and recurrence of the shifted alternating binomial power sums.** Let
$p_{\ell,m}(x, y) = \sum_{k=0}^{m} (-1)^k \binom{m}{k} (kx + y)^\ell$ and, for a complex number
$n$, let $c_{\ell,m}(n) = p_{\ell,m}(1, n + 1)$. For natural numbers $\ell, m \ge 1$ and every
complex number $n$, the complex derivative of $c_{\ell,m}$ at $n$ is $\ell\, c_{\ell-1,m}(n)$, and
$c_{\ell,m}(n) = (m + n + 1)\, c_{\ell-1,m}(n) - m\, c_{\ell-1,m-1}(n)$.

The variable $n$ is complex here because the paper differentiates in $n$.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Corollary 4, Equation (3.38) (`integers-2024-A70-cor-4`). -/
public theorem_wanted carlitzSum_deriv_and_recurrence {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (n : ℂ) :
    deriv (fun z => alternatingBinomialPowerSum ℓ m 1 (z + 1)) n =
        ℓ * alternatingBinomialPowerSum (ℓ - 1) m 1 (n + 1) ∧
      alternatingBinomialPowerSum ℓ m 1 (n + 1) =
        (m + n + 1) * alternatingBinomialPowerSum (ℓ - 1) m 1 (n + 1) -
          m * alternatingBinomialPowerSum (ℓ - 1) (m - 1) 1 (n + 1)

end

end MetaMathlibExt
