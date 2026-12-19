/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Littlewood–Paley dyadic projections and square function -/

@[expose] public section

namespace WantedExt.Analysis.LittlewoodPaley

open Filter Topology
open scoped ContDiff SchwartzMap

/-- The data of a Littlewood–Paley decomposition of the complex Schwartz space on `ℝ^d`: the
homogeneous projections `Ṗ_j` for `j ∈ ℤ`, the low-frequency projection `P_{≤0}` and the square
function `S`. The specification in `littlewoodPaleyDecomposition` constrains each field. -/
private structure LittlewoodPaleyData (d : ℕ) where
  /-- The homogeneous projections `Ṗ_j`. -/
  homogeneous : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
  /-- The low-frequency projection `P_{≤0}`. -/
  lowFrequency : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
  /-- The square function `S`. -/
  squareFunction : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → EuclideanSpace ℝ (Fin d) → ℝ

/-- **Littlewood–Paley dyadic projections and square function.** Let `d ≥ 1`, let `ℝ^d` be the
Euclidean space `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, and let
`𝓕 f(ξ) = ∫ f(x) e^{-2πi⟨x, ξ⟩} dx` be the Fourier transform of a complex Schwartz function
`f ∈ 𝓢(ℝ^d)` (`SchwartzMap.fourierTransformCLM`). Let `φ : ℝ^d → ℝ` be a smooth, compactly
supported, radial function with values in `[0, 1]`, supported in the closed annulus
`1/2 ≤ ‖ξ‖ ≤ 2`, such that `∑_{j ∈ ℤ} φ(2^{-j} ξ) = 1` for every `ξ ≠ 0`. Put
`ψ(ξ) = 1 - ∑_{j ≥ 1} φ(2^{-j} ξ)`.

Then there are maps `Ṗ_j` for `j ∈ ℤ` and `P_{≤0}` from `𝓢(ℝ^d)` to itself and, for each
`f ∈ 𝓢(ℝ^d)`, a function `S f : ℝ^d → ℝ`, such that:
* `𝓕(Ṗ_j f)(ξ) = φ(2^{-j} ξ) 𝓕 f(ξ)` for all `j`, `f` and `ξ`;
* `𝓕(P_{≤0} f)(ξ) = ψ(ξ) 𝓕 f(ξ)` for all `f` and `ξ`;
* `ψ(0) = 1`, and `ψ` vanishes outside the closed ball `‖ξ‖ ≤ 2`;
* `f = P_{≤0} f + ∑_{j ≥ 1} Ṗ_j f` in `𝓢(ℝ^d)`: the partial sums
  `P_{≤0} f + ∑_{j = 1}^{N} Ṗ_j f` converge to `f` in the topology of `𝓢(ℝ^d)` as `N → ∞`;
* for every `f` and `x`, the series `∑_{j ∈ ℤ} |Ṗ_j f(x)|²` converges, and
  `S f(x) = (∑_{j ∈ ℤ} |Ṗ_j f(x)|²)^{1/2}`;
* for each `f`, the function `S f` is measurable and takes only nonnegative values.

The page assumes `d ≥ 1`, that `φ` is compactly supported, that its values lie in `[0, 1]` and
that it is radial; the specification does not need these, and the annulus condition already makes
`φ` compactly supported, so these hypotheses carry a leading underscore.

Source: L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
Springer (2014), doi:10.1007/978-1-4939-1194-3, §6.1.1, pp. 420–421: Definition 6.1.1 (the
Littlewood–Paley operators `Δ_j`, whose multipliers are `ξ ↦ Ψ̂(2^{-j} ξ)`), the square function
`(∑_{j ∈ ℤ} |Δ_j f|²)^{1/2}`, and condition (6.1.7) of Theorem 6.1.2 (`Ψ̂` compactly supported
away from the origin with `∑_{j ∈ ℤ} Ψ̂(2^{-j} ξ) = 1` for `ξ ≠ 0`). Exercise 6.1.10, p. 437,
gives the low-frequency projection with symbol normalized to `1` at the origin and states the
inhomogeneous decomposition identity. The source does not prove the complement-symbol support
bound in this formulation, convergence in the Schwartz topology, or pointwise summability of
the homogeneous square-function series at every `x`. -/
public def_wanted littlewoodPaleyDecomposition (d : ℕ) (_hd : 1 ≤ d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ ∞ φ) (_hφc : HasCompactSupport φ)
    (_hφI : ∀ ξ, φ ξ ∈ Set.Icc (0 : ℝ) 1) (_hφr : ∀ ξ η, ‖ξ‖ = ‖η‖ → φ ξ = φ η)
    (hφs : Function.support φ ⊆ {ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2})
    (hφ1 : ∀ ξ, ξ ≠ 0 → ∑' j : ℤ, φ ((2 : ℝ) ^ (-j) • ξ) = 1) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ξ => 1 - ∑' j : ℕ, φ ((2 : ℝ) ^ (-((j : ℤ) + 1)) • ξ)
    {L : LittlewoodPaleyData d //
      (∀ (j : ℤ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)),
        SchwartzMap.fourierTransformCLM ℂ (L.homogeneous j f) ξ =
          φ ((2 : ℝ) ^ (-j) • ξ) • SchwartzMap.fourierTransformCLM ℂ f ξ) ∧
      (∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)),
        SchwartzMap.fourierTransformCLM ℂ (L.lowFrequency f) ξ =
          ψ ξ • SchwartzMap.fourierTransformCLM ℂ f ξ) ∧
      ψ 0 = 1 ∧ Function.support ψ ⊆ Metric.closedBall 0 2 ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Tendsto (fun N : ℕ =>
            L.lowFrequency f + ∑ j ∈ Finset.range N, L.homogeneous ((j : ℤ) + 1) f)
          atTop (𝓝 f)) ∧
      (∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
        Summable (fun j : ℤ => ‖L.homogeneous j f x‖ ^ 2) ∧
          L.squareFunction f x = Real.sqrt (∑' j : ℤ, ‖L.homogeneous j f x‖ ^ 2)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Measurable (L.squareFunction f) ∧ ∀ x, 0 ≤ L.squareFunction f x)}

end WantedExt.Analysis.LittlewoodPaley
