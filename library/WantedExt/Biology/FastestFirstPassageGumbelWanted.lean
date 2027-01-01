/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SlowestFirstPassage.Centering
public import Domains.Biology.Dynamics.SlowestFirstPassage.OrderStatistic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.Gumbel

/-!
# Gumbel limits for minima of independent first-passage times
-/

namespace ProbabilityTheory

open Filter MeasureTheory Real MetaMathlibExt
open scoped Topology
open WantedExt.Biology.SlowestFirstPassageWanted (lowerLambertW slowestOrderStatistic)

/-- Let `τ` be a sequence of independent identically distributed, measurable, almost surely
nonnegative real passage times. Suppose `P(τ₀ ≤ t) / (A t^p exp(-C/t)) → 1` as `t ↓ 0`,
where `A, C > 0` and `p` is real. Write `T N` for the minimum of observations `0, …, N-1`,
the last in decreasing order. Its value at `N = 0` is set to zero.

With `L = log(AN)`, the location and scale for `p = 0` are `b = C/L` and `a = b/L`.
Otherwise they are `b = C/(p W)` and `a = b/(p (1+W))`, with `W` evaluated at
`z = (C/p) (AN)^(1/p)` on the principal branch for positive `p`, the lower branch for
negative `p`. Eventually `z` lies in the branch domain and `W` is its unique preimage there.
For negative `p`, `z` is negative for positive `N` and tends to zero. The alternative scale is
`a' = C/(log N)^2` and location `b' = C/log N + a' (p log(log N) - log(A C^p))`.
Both scales and `b` are eventually positive. Only eventual values matter in the limits.

Under either normalisation the minimum converges in law to the same real probability law
`Q`. At every real `x` the survival probabilities tend to its survival `exp(-exp x)`,
the standard Gumbel CDF for maxima evaluated at `-x`.

If some nonempty minimum is integrable, the signed moments of `(T N - b N)/a N` of each
positive integer order are eventually finite and tend to the corresponding finite moments
of `Q`. The minimum eventually has a finite second moment, with mean `b - γ a + o(a)`
asymptotic to `C/log N` and variance `(π²/6) a² + o(a²)`, where `γ` is Euler's constant.

Source: [S. D. Lawley, *Distribution of extreme first passage times of diffusion*,
Journal of Mathematical Biology 80 (2020), 2301–2325 (Theorems 1–3)
(not read; unverified)][lawley2020extreme]. -/
public theorem_wanted tendsto_fastestFirstPassage_gumbel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hnonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ τ i ω)
    (A C p : ℝ) (hA : 0 < A) (hC : 0 < C)
    (htail : Tendsto (fun t : ℝ => (1 - P.real {ω | t < τ 0 ω}) /
      (A * t ^ p * exp (-C / t))) (𝓝[>] 0) (𝓝 1)) :
    let T := fun N : ℕ => slowestOrderStatistic τ (N - 1) N
    let z := fun N : ℕ => C / p * (A * N) ^ (1 / p)
    let W := fun N => if 0 < p then lambertW (z N) else lowerLambertW (z N)
    let b := fun N : ℕ => if p = 0 then C / log (A * N) else C / (p * W N)
    let a := fun N => if p = 0 then b N / log (A * N) else b N / (p * (1 + W N))
    let a' := fun N : ℕ => C / (log N) ^ 2
    let b' := fun N : ℕ => C / log N + a' N * (p * log (log N) - log (A * C ^ p))
    let Y := fun N ω => (T N ω - b N) / a N
    let Y' := fun N ω => (T N ω - b' N) / a' N
    (0 < p → ∀ᶠ N in atTop, ∃ h : -exp (-1) < z N,
      W N = (existsUnique_lambertMap_preimage (z N) h).exists.choose.val) ∧
    (p < 0 → (∀ N, 0 < N → z N < 0) ∧ Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∃ h : z N ∈ Set.Ioo (-exp (-1)) 0,
        W N = (existsUnique_lambertMap_lower_preimage h.1.le h.2).exists.choose.val) ∧
    (∀ᶠ N in atTop, 0 < b N ∧ 0 < a N ∧ 0 < a' N) ∧
    ∃ Q : ProbabilityMeasure ℝ,
      let μ := (Q : Measure ℝ)
      let converges := fun Z : ℕ → Ω → ℝ =>
        TendstoInDistribution Z atTop id (fun _ => P) μ ∧
        ∀ x : ℝ, Tendsto (fun N => P.real {ω | x < Z N ω}) atTop (𝓝 (gumbelCDF 0 1 (-x)))
      (∀ x : ℝ, μ.real (Set.Ioi x) = gumbelCDF 0 1 (-x)) ∧ converges Y ∧ converges Y' ∧
      ((∃ N, 0 < N ∧ Integrable (T N) P) →
        (∀ m : ℕ, 0 < m → Integrable (fun x : ℝ => x ^ m) μ ∧
          (∀ᶠ N in atTop, Integrable (fun ω => Y N ω ^ m) P) ∧
          Tendsto (fun N => ∫ ω, Y N ω ^ m ∂P) atTop (𝓝 (∫ x, x ^ m ∂μ))) ∧
        (∀ᶠ N in atTop, MemLp (T N) 2 P) ∧
        Asymptotics.IsLittleO atTop
          (fun N => (∫ ω, T N ω ∂P) - (b N - eulerMascheroniConstant * a N)) a ∧
        Asymptotics.IsLittleO atTop
          (fun N => variance (T N) P - π ^ 2 / 6 * a N ^ 2) (fun N => a N ^ 2) ∧
        Asymptotics.IsEquivalent atTop (fun N => ∫ ω, T N ω ∂P) (fun N => C / log N))

end ProbabilityTheory
