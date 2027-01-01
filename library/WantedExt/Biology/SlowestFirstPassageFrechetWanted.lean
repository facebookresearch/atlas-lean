/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SlowestFirstPassage.OrderStatistic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Slowest first-passage times with a power-law tail

The Fréchet limit, joint order-statistic limit and moment threshold of Lawley and Johnson.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageFrechetWanted

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
open WantedExt.Biology.SlowestFirstPassageWanted (slowestOrderStatistic)

/-- Let `τ i` be independent copies of an almost surely positive real first-passage time with
`P(τ > t) ~ (λt)^{-p}` as `t → ∞`, for `λ, p > 0`. Write `T(k,N)` for the `(k+1)`-st slowest
of the first `N` times for `N > k`, and set `T(k,N) = 0` otherwise. For each fixed natural
`k`, `λ T(k,N) / N^{1/p}` converges in law to
`Zₖ = (E₁ + ⋯ + E_{k+1})^{-1/p}`, where the `Eᵢ` are independent unit-rate exponentials.
Both sequences of random variables are measurable and indexed from zero in Lean. The last
`k+1` order statistics, scaled alike and listed from `T(k,N)` to `T(0,N)`, converge jointly
to `(Zₖ, …, Z₀)` using the same exponentials. The CDF of `Zₖ` vanishes for `z ≤ 0` and is
`Γ(k+1, z^{-p}) / k!` for `z > 0`, with the upper incomplete gamma written as an integral.
At `k = 0` this is the Fréchet CDF `exp(-z^{-p})` on the positive half-line.

For `N > k` the moment of real order `m ≥ (k+1)p` is infinite. For `0 < m < (k+1)p` it is
finite and asymptotic to `λ^{-m} N^{m/p} Γ(k+1-m/p) / Γ(k+1)` as `N → ∞`. In particular,
if `p ≤ 1 < (k+1)p` and `N > k`, a single searcher has infinite mean but `T(k,N)` has finite
mean, including the second slowest when `p = 1` and `N ≥ 2`.

Source: [S. D. Lawley and J. Johnson, *Slowest first passage times, redundancy, and menopause
timing*, J. Math. Biol. (2023), doi:10.1007/s00285-023-01921-9; arXiv:2206.09255.
Numbering as in arXiv v2: Section 2.3, Theorems 5 and 6 and display (21) (journal version:
Theorems 4 and 5)][lawleyJohnson2023slowest]. -/
public theorem_wanted slowest_firstPassage_frechet_limits
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < τ 0 ω)
    (rate p : ℝ) (hRate : 0 < rate) (hp : 0 < p)
    (htail : Asymptotics.IsEquivalent atTop (fun t : ℝ => (P {ω | t < τ 0 ω}).toReal)
      (fun t : ℝ => (rate * t) ^ (-p)))
    (E : ℕ → Ω' → ℝ) (hE : ∀ i, Measurable (E i))
    (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) :
    let X := fun k N ω => rate * slowestOrderStatistic τ k N ω / (N : ℝ) ^ (1 / p)
    let Z := fun (k : ℕ) ω => PoissonProcess.arrivalTime E (k + 1) ω ^ (-1 / p)
    let moment := fun k N (m : ℝ) => ∫⁻ ω, ENNReal.ofReal (slowestOrderStatistic τ k N ω ^ m) ∂P
    (∀ k : ℕ,
      TendstoInDistribution (X k) atTop (Z k) (fun _ => P) Q ∧
      (∀ z : ℝ, (Q {ω | Z k ω ≤ z}).toReal =
        if 0 < z then (∫ u in Set.Ici (z ^ (-p)), u ^ k * exp (-u)) / (k.factorial : ℝ)
        else 0) ∧
      TendstoInDistribution (fun N ω (j : Fin (k + 1)) => X (k - j.val) N ω)
        atTop (fun ω (j : Fin (k + 1)) => Z (k - j.val) ω) (fun _ => P) Q) ∧
    (∀ z : ℝ, 0 < z → (Q {ω | Z 0 ω ≤ z}).toReal = exp (-(z ^ (-p)))) ∧
    (∀ k N : ℕ, k < N → ∀ m : ℝ, (k + 1 : ℝ) * p ≤ m → moment k N m = ∞) ∧
    (∀ (k : ℕ) (m : ℝ), 0 < m → m < (k + 1 : ℝ) * p →
      (∀ N : ℕ, k < N → moment k N m < ∞) ∧
      Asymptotics.IsEquivalent atTop (fun N => (moment k N m).toReal)
        (fun N : ℕ => rate ^ (-m) * (N : ℝ) ^ (m / p) *
          Gamma (k + 1 - m / p) / Gamma (k + 1))) ∧
    (∀ k N : ℕ, k < N → p ≤ 1 → 1 < (k + 1 : ℝ) * p →
      (∫⁻ ω, ENNReal.ofReal (τ 0 ω) ∂P) = ∞ ∧ moment k N 1 < ∞)

end WantedExt.Biology.SlowestFirstPassageFrechetWanted
