/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SharpMeanExtinctionQSD
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import MathlibExt.Probability.TotalVariationDistance
public import Domains.Biology.PopulationDynamics.KilledBirthDeathSpectrum

@[expose] public section

namespace WantedExt.Biology.SharpMeanExtinctionQSD

open Asymptotics Filter MeasureTheory Set PopulationDynamics.BirthDeath
open WantedExt.Biology.KilledBirthDeathSpectrumWanted
open MathlibExt.Probability.TotalVariationDistance
open scoped Topology

/-- **Sharp mean extinction time from the quasi-stationary distribution.**
The per-capita birth and death rates `b,d` are positive, differentiable and nondecreasing on
`[0,∞)`, with `b(0) > d(0)`, `b/d → 0` at infinity, and a unique positive crossing `xstar`,
where their derivatives differ. The reciprocal of `x d(x)` is integrable from `xstar/2` to
infinity; `d'/d` is bounded above and `log(d/b)` is nondecreasing on the half-line. The
potential `H(x) = ∫_{xstar}^x log(d/b)` is three times differentiable there, with
`(1+x²)|H'''(x)|` bounded. Derivatives at zero are one-sided. At each real scale `K > 1`,
the reversible weights satisfy `πₙ μₙ² → 0` and `P K` is the transition law absorbed at zero
with birth and death rates `λₙ = n b(n/K)` and `μₙ = n d(n/K)`.

Then `c = ∫₀ˣˢᵗᵃʳ log(b/d) = H(0) > 0` and `H''(xstar) > 0`. Write `-ρⱼ` for the eigenvalues
of the closed killed generator in decreasing order. There is a positive principal eigenvector
`φ` in weighted ℓ². The unique quasi-stationary law `ν` has masses `πₙ φₙ / ∑ᵢ πᵢ φᵢ` on
positive states, and its killed law at time `t > 0` is `exp(-ρ₀ t) ν`. Its mean extinction
time is exactly `1/ρ₀`. As `K → ∞`, it equals `sqrt(2π) exp(Kc)` divided by
`(sqrt(λ₁/μ₁) - sqrt(μ₁/λ₁)) sqrt(K H''(xstar)) xstar b(xstar)`, with relative error
`O((log K)³ / sqrt K)`. The prefactor is only used eventually, not at a finite scale where
`λ₁ = μ₁`. Some `g > 0` gives `ρ₁ − ρ₀ ≥ g/log K` for all sufficiently large real `K` and
for every integer `K ≥ 2`.

Let `N = floor(K xstar)` and `u(n) = ∑_{k<n} ∏_{j=1}^k μⱼ/λⱼ`; equivalently for `n ≥ 1`,
`u(n) = 1 + ∑_{j=1}^{n-1} 1/(λⱼ πⱼ)`. Put `α = u(n)/u(N)` below `N` and `α = 1` at or
above `N` (in particular when `N = 0`). There are `a,c₁,C > 0`, independent of `K,n,t`,
such that for all `K > 1`, `n ≥ 1` and `t ≥ 0` the total variation distance of the law
from `n` to `αν + (1-α)δ₀` is at most `C` times the sum of `K^(3/2) log K exp(-cK)`,
`1-exp(-ρ₀t)`, `K exp(-at/4)` and `K^(3/4) exp(c₁K) exp(-ρ₁t/2)`.

Sources: J.-R. Chazottes, P. Collet and S. Méléard, “Sharp asymptotics for the quasi-stationary
distribution of birth-and-death processes”, https://arxiv.org/abs/1406.1742v2, §2 (including
(2.15)), Theorems 3.1–3.3, Proposition 3.4, Corollary 3.5, Theorem 3.6 (3.5);
Probability Theory and Related Fields 164 (2016), 285–332,
https://doi.org/10.1007/s00440-014-0612-6.
The real-parameter gap estimate uses the large-`K` regime of §6, not a uniform bound down to
`K = 1`; the integer formulation includes the finitely many smaller positive gaps. -/
public theorem_wanted sharpMeanExtinctionTime (b d : ℝ → ℝ) (xstar : ℝ)
    (P : ℝ → ℝ → ℕ → PMF ℕ)
    (hb : ∀ x ∈ Ici 0, 0 < b x) (hd : ∀ x ∈ Ici 0, 0 < d x)
    (hb_diff : DifferentiableOn ℝ b (Ici 0)) (hd_diff : DifferentiableOn ℝ d (Ici 0))
    (hb_mono : MonotoneOn b (Ici 0)) (hd_mono : MonotoneOn d (Ici 0))
    (hzero : d 0 < b 0) (hratio : Tendsto (fun x => b x / d x) atTop (𝓝 0))
    (hx : 0 < xstar) (hcross : b xstar = d xstar)
    (hunique : ∀ x > 0, b x = d x → x = xstar)
    (htrans : deriv b xstar ≠ deriv d xstar)
    (hint : IntegrableOn (fun x => 1 / (x * d x)) (Ici (xstar / 2)))
    (hbound : ∃ M : ℝ, ∀ x ∈ Ici 0, derivWithin d (Ici 0) x / d x ≤ M)
    (hlog : MonotoneOn (fun x => Real.log (d x / b x)) (Ici 0))
    (hH : ∀ j : ℕ, j < 3 → DifferentiableOn ℝ
      (iteratedDerivWithin j (potential b d xstar) (Ici 0)) (Ici 0))
    (hHbound : ∃ M : ℝ, ∀ x ∈ Ici 0,
      (1 + x ^ 2) * |iteratedDerivWithin 3 (potential b d xstar) (Ici 0) x| ≤ M) :
    -- At unit scale the existing weighted operator evaluates its profiles at integer states.
    -- Encoding a real K in the profiles gives exactly the source rates, even for noninteger K.
    let profile (f : ℝ → ℝ) (K x : ℝ) := x * f (x / K)
    let rate (f : ℝ → ℝ) (K : ℝ) := populationRate (profile f K) 1
    let w (K : ℝ) := populationWeight (profile b K) (profile d K) 1
    let c := ∫ x in (0 : ℝ)..xstar, Real.log (b x / d x)
    let κ := iteratedDerivWithin 2 (potential b d xstar) (Ici 0) xstar
    let pref (K : ℝ) := Real.sqrt (2 * Real.pi) * Real.exp (K * c) /
      ((Real.sqrt (rate b K 1 / rate d K 1) - Real.sqrt (rate d K 1 / rate b K 1)) *
        Real.sqrt (K * κ) * xstar * b xstar)
    let u (K : ℝ) := MathlibExt.Probability.BirthDeathChain.scale (rate b K) (rate d K)
    let α (K : ℝ) (n : ℕ) := if n < ⌊K * xstar⌋₊ then u K n / u K ⌊K * xstar⌋₊ else 1
    (∀ K > 1, Tendsto (fun j : ℕ => w K j * (rate d K (j + 1)) ^ 2) atTop (𝓝 0)) →
    (∀ K > 1, IsAbsorbedBirthDeathTransition (rate b K) (rate d K) (P K)) →
    0 < c ∧ c = potential b d xstar 0 ∧ 0 < κ ∧
    ∃ (ρ : ℝ → ℕ → ℝ) (ν : ℝ → PMF ℕ),
      (∀ K > 1, IsKilledEigenvalueEnumeration (profile b K) (profile d K) 1 (ρ K) ∧
        (∃ (φ : ℕ → ℝ) (v : PopulationHilbert), (∀ j, 0 < φ j) ∧
          (∀ j, v j = Real.sqrt (w K j) * φ j) ∧
          (v, (-ρ K 0) • v) ∈ killedGraph (profile b K) (profile d K) 1 ∧
          Summable (fun j => w K j * φ j) ∧
          ∀ j, (ν K (j + 1)).toReal = w K j * φ j / (∑' i, w K i * φ i)) ∧
        (∀ η, IsExtinctionQSD (P K) η ↔ η = ν K) ∧
        (∀ t > 0, ∀ A ⊆ Ioi 0, ((ν K).bind (P K t)).toMeasure.real A =
          Real.exp (-ρ K 0 * t) * (ν K).toMeasure.real A) ∧
        meanExtinctionTime (P K) (ν K) = 1 / ρ K 0) ∧
      (∃ ε : ℝ → ℝ, (ε =O[atTop] fun K : ℝ => (Real.log K) ^ 3 / Real.sqrt K) ∧
        ∀ᶠ K in atTop, meanExtinctionTime (P K) (ν K) = pref K * (1 + ε K)) ∧
      (∃ g > 0, (∀ᶠ K : ℝ in atTop, g / Real.log K ≤ ρ K 1 - ρ K 0) ∧
        ∀ k : ℕ, 1 < k → g / Real.log k ≤ ρ k 1 - ρ k 0) ∧
      ∃ a > 0, ∃ c₁ > 0, ∃ C > 0, ∀ K > 1, ∀ n : ℕ, 0 < n → ∀ t ≥ 0,
        totalVariationDist (P K t n).toMeasure
          ((α K n).toNNReal • (ν K).toMeasure + (1 - α K n).toNNReal • Measure.dirac 0) ≤
        C * (K ^ (3 / 2 : ℝ) * Real.log K * Real.exp (-c * K) + (1 - Real.exp (-ρ K 0 * t)) +
          K * Real.exp (-a * t / 4) + K ^ (3 / 4 : ℝ) * Real.exp (c₁ * K) *
            Real.exp (-ρ K 1 * t / 2))

end WantedExt.Biology.SharpMeanExtinctionQSD
