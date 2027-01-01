/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Extinction time of the subcritical stochastic SIS logistic epidemic

The stochastic SIS logistic epidemic in a population of size `N` is the continuous-time Markov
chain `X` on `{0, …, N}` (the number of infectives) with jumps `x → x + 1` at rate
`λ x (1 - x / N)` and `x → x - 1` at rate `μ x`. The state `0` is absorbing; `T_N` is its
hitting time. Brightwell, House and Luczak (2018, Theorem 1.1) showed that in the subcritical
regime, with `λ = λ(N)` and `μ = μ(N)` bounded away from `0` and `∞`,
`(μ - λ) √N → ∞` and a deterministic initial state with `X_N(0) (μ - λ) → ∞`,

  `(μ - λ) T_N - (log N + 2 log (μ - λ) - log (1 + (μ - λ) N / (λ X_N(0))) - log μ - log λ)`

converges in distribution to the standard Gumbel law `P(W ≤ w) = exp (-exp (-w))`
(`ProbabilityTheory.gumbelCDF 0 1 w`), and that
the corresponding expansion of `E T_N` holds with the Euler–Mascheroni constant (the mean of
`W`) as the constant term.

The chain is the continuous-time Markov chain of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`, built from its rate matrix,
and `T_N` is `ProbabilityTheory.ctmcHittingTime`. The deterministic logistic SIS model is in
`Domains.Biology.Epidemiology.SIS`.

Sources: G. Brightwell, T. House and M. Luczak, "Extinction times in the subcritical
stochastic SIS logistic epidemic", J. Math. Biol. (2018), Theorem 1.1 and
Eq. (1.4) (arXiv:1312.7449).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SISLogisticRateMatrix
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Biology.Epidemiology.SISLogisticExtinctionTimeTendstoMeanExtinctionTime
public import Domains.Biology.Epidemiology.SISLogisticExtinctionTimeTendstoExtinctionTimeGumbel

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology

end WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted
