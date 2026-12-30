/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Allelic and demographic persistence in the SAS-CFF model

The planned result is unverified. It concerns the long-run behaviour of allele frequencies and
density when both respond to the same sequence of random fitness matrices. The model reference
is Schreiber's unrefereed preprint, arXiv:1902.03507v2,
§§2.1–2.2 and Appendix B (not read; unverified).
-/

public section

open Filter MeasureTheory Topology
open MathlibExt.Biology.PopulationGenetics.Selection

namespace WantedExt.Biology.PopulationGenetics

/-- **Allelic and demographic persistence in the SAS-CFF model (planned, unverified).**
For `k ≥ 2` alleles let the vectors `Z(t)` be independent draws from a fixed bounded law with zero
means, unit variances and common off-diagonal covariance `-1/(k-1) ≤ ρ < 1`. With real drift
`μ` and scale `σ > 0`, put `Yᵢ = 1 + ε²μ + εσZᵢ` and assign genotype `ij` fitness
`φ((Yᵢ + Yⱼ)/2)`, with `φ` three times continuously differentiable and `φ(1) = φ'(1) = 1`.
Write `γ = φ''(1) - 1`. Frequencies `X` in the probability simplex undergo diploid selection
under random mating: `Xᵢ' = Xᵢ Wᵢ/W` for row mean `Wᵢ` and population mean `W`, both weighted
by `X`. Density evolves by `N' = N W f(N)` with `f(0) = 1` and limit zero at infinity.
For small enough `ε > 0`, bounded noise confines the activities to a compact interval around
one where `φ` is positive (A1). For each such `ε` assume a single `K > 0` works for every
initial frequency vector and nonnegative density: almost surely `N(t)` eventually stays in
`[0,K]` (A2). We also assume `φ` is nondecreasing and `f` is strictly positive and nonincreasing
on `[0,∞)` with right limit one at zero. These are extra hypotheses, not consequences of the
bounds or the endpoint values.

For allele loss, let `D(t)` be the distance in the maximum norm from `X(t)` to the faces of
the simplex where some frequency vanishes. For population extinction use `D(t) = N(t)`. For
joint persistence take the smaller of these two distances. From each deterministic start
outside the relevant extinction set, persistence requires both of the following:

* For every `η > 0` and all sufficiently small `δ > 0`, the probability of `D(t) ≤ δ` is
  below `η` for all sufficiently large `t`.
* Almost surely, for every `η > 0` and all sufficiently small `δ > 0`, the fraction of
  generations `1,…,T` with `D(t) ≤ δ` is below `η` for all sufficiently large `T`.

Both time thresholds may depend on `δ`. In the second bound the radius and time thresholds
may also depend on the path. Neither bound requires a limit at fixed radius.

For all sufficiently small `ε > 0` put `b = μ + σ²γ/2`. Consider a stationary frequency law
`π` whose path law is ergodic under the one-step shift. Its residents form a fixed set of
alleles that almost surely have positive frequency, with all others absent. Draw `X` from
`π` independently of the next noise vector. The invasion rate is `rᵢ = E log(Wᵢ/W)` and the
low-density population growth rate is `r_N = E log W`. For every `O(ε³)` below the absolute
error is at most `C ε³` with one `C > 0` independent of `ε`, `π` and the allele.

* If exactly `ℓ < k` alleles are present almost surely, each absent allele has
  `rᵢ = -ε²σ²(1-ρ)γ/(4ℓ) + O(ε³)`.
* If `γ < 0`, frequencies persist away from the simplex boundary. If `γ > 0`, from any initial
  frequencies one allele tends to frequency one almost surely, with positive chance for each
  initially present allele.
* For `γ > 0`, on each single-allele law `r_N = ε²b + O(ε³)`. If `γ > 0` and `b > 0`,
  density persists away from zero for any initial frequencies and positive initial density.
  If `γ > 0` and `b < 0`, density tends to zero almost surely.
* For `γ < 0`, every ergodic law with all alleles resident satisfies
  `r_N = ε²(b + σ²γ(γ-1)(1-ρ)(1-1/k)/(2(1-2γ))) + O(ε³)`. If every such law has
  positive `r_N`, there is joint persistence starting with positive density and all alleles.
  If all have negative `r_N`, density tends to zero almost surely. Both extinction conclusions
  allow every initial frequency vector and every nonnegative initial density.

The source does not state or prove this modified target as formulated here (§§2.1–2.2,
(2)–(3), Lemmas 3.1–3.3, Theorems 3.1–3.3 and Appendix B, pp. 19–20) (not read; unverified).
The modifications are explicit positivity of `f` on nonnegative densities and right continuity
at zero, eventual bounds instead of fixed-radius limits, and a common error bound across
resident laws. Both signs of `b` are tested only under `γ > 0`; when `γ < 0` the sign tests
quantify over all full-resident ergodic laws.

Source: [S. J. Schreiber, *When do factors promoting balanced selection also promote population
persistence? A demographic perspective on Gillespie's SAS-CFF model* (unrefereed preprint,
arXiv:1902.03507v2, 2019, §§2.1–2.2, (1)–(7), Lemmas 3.1–3.3, Theorems 3.1–3.3 and
Appendix B, pp. 19–20) (not read; unverified)][schreiber2019sas]. -/
theorem_wanted sasCff_persistence (k : ℕ) (hk : 2 ≤ k) (μ σ ρ : ℝ) (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Ico (-1 / ((k : ℝ) - 1)) 1)
    (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    (hbounded : ∃ B : ℝ, ∀ᵐ z ∂ν, ∀ i, |z i| ≤ B)
    (hmean : ∀ i, (∫ z, z i ∂ν) = 0) (hvar : ∀ i, (∫ z, (z i) ^ 2 ∂ν) = 1)
    (hcov : ∀ i j, i ≠ j → (∫ z, z i * z j ∂ν) = ρ)
    (φ f : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (hinc : Monotone φ)
    (hval : φ 1 = 1) (hslope : deriv φ 1 = 1)
    (hf : ∀ n, 0 ≤ n → 0 < f n) (hdec : AntitoneOn f (Set.Ici 0))
    (hzero : f 0 = 1) (hlow : Tendsto f (𝓝[>] 0) (𝓝 1)) (hhigh : Tendsto f atTop (𝓝 0)) :
    let Δ := Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot.freqSimplex k
    let boundary := {x ∈ Δ | ∃ i, x i = 0}
    let P : Measure (ℕ → Fin k → ℝ) := Measure.infinitePi fun _ => ν
    let γ := deriv (deriv φ) 1 - 1
    let b := μ + σ ^ 2 * γ / 2
    let Y (ε : ℝ) (z : Fin k → ℝ) (i : Fin k) := 1 + ε ^ 2 * μ + ε * σ * z i
    let w (ε : ℝ) (z : Fin k → ℝ) (i j : Fin k) := φ ((Y ε z i + Y ε z j) / 2)
    let X (ε : ℝ) (x : Fin k → ℝ) (ω : ℕ → Fin k → ℝ) : ℕ → Fin k → ℝ :=
      Nat.rec x fun t p => diploidSelect p (w ε (ω t))
    let N (ε : ℝ) (x : Fin k → ℝ) (n : ℝ) (ω : ℕ → Fin k → ℝ) : ℕ → ℝ :=
      Nat.rec n fun t d => d * diploidMeanFitness (X ε x ω t) (w ε (ω t)) * f d
    let smallNearBoundary (u : ℝ → ℕ → ℝ) := ∀ η : ℝ, 0 < η →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ t in atTop, u δ t < η
    let persists (d : (ℕ → Fin k → ℝ) → ℕ → ℝ) :=
      smallNearBoundary (fun δ t => P.real {ω | d ω t ≤ δ}) ∧
      ∀ᵐ ω ∂P, smallNearBoundary fun δ T =>
        (∑ t ∈ Finset.range T, if d ω (t + 1) ≤ δ then (1 : ℝ) else 0) / T
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Δ, ∀ n : ℝ, 0 ≤ n →
      ∀ᵐ ω ∂P, ∀ᶠ t in atTop, N ε x n ω t ∈ Set.Icc 0 K) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let resident (π : Measure (Fin k → ℝ)) (s : Finset (Fin k)) :=
        IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, x ∈ Δ ∧ ∀ i, 0 < x i ↔ i ∈ s) ∧
        Ergodic (fun xs : ℕ → Fin k → ℝ => fun t => xs (t + 1))
          ((π.prod P).map fun q => X ε q.1 q.2)
      let r (π : Measure (Fin k → ℝ)) :=
        ∫ q, Real.log (diploidMeanFitness q.1 (w ε q.2)) ∂(π.prod ν)
      let invasion (π : Measure (Fin k → ℝ)) (i : Fin k) :=
        ∫ q, Real.log (marginalFitness q.1 (w ε q.2) i /
          diploidMeanFitness q.1 (w ε q.2)) ∂(π.prod ν)
      let extinct := ∀ x ∈ Δ, ∀ n : ℝ, 0 ≤ n →
        ∀ᵐ ω ∂P, Tendsto (N ε x n ω) atTop (𝓝 0)
      let gap (x : Fin k → ℝ) (ω : ℕ → Fin k → ℝ) (t : ℕ) :=
        Metric.infDist (X ε x ω t) boundary
      (∀ π s, resident π s → ∀ i ∉ s,
        |invasion π i + ε ^ 2 * σ ^ 2 * (1 - ρ) * γ / (4 * s.card)| ≤ C * ε ^ 3) ∧
      (γ < 0 → ∀ x ∈ Δ, x ∉ boundary → persists (gap x)) ∧
      (0 < γ → ∀ x ∈ Δ,
        let fixes (i : Fin k) (ω : ℕ → Fin k → ℝ) :=
          Tendsto (fun t => X ε x ω t i) atTop (𝓝 1)
        (∀ᵐ ω ∂P, ∃ i, fixes i ω) ∧ ∀ i, 0 < x i → 0 < P {ω | fixes i ω}) ∧
      (0 < γ →
        (∀ π i, resident π {i} → |r π - ε ^ 2 * b| ≤ C * ε ^ 3) ∧
        (0 < b → ∀ x ∈ Δ, ∀ n : ℝ, 0 < n → persists (N ε x n)) ∧
        (b < 0 → extinct)) ∧
      (γ < 0 →
        let full (π : Measure (Fin k → ℝ)) := resident π Finset.univ
        let gain := σ ^ 2 * γ * (γ - 1) * (1 - ρ) * (1 - 1 / (k : ℝ)) / (2 * (1 - 2 * γ))
        (∀ π, full π → |r π - ε ^ 2 * (b + gain)| ≤ C * ε ^ 3) ∧
        ((∀ π, full π → 0 < r π) → ∀ x ∈ Δ, x ∉ boundary → ∀ n : ℝ, 0 < n →
          persists (fun ω t => min (N ε x n ω t) (gap x ω t))) ∧
        ((∀ π, full π → r π < 0) → extinct))

end WantedExt.Biology.PopulationGenetics
