/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Matrix

/-!
# Limit cycles of aligned periodic domain sequences in Glass networks

Farcot and Gouzé's alternative theorem for piecewise-affine gene network models: along a
periodic sequence of regular domains with unique exit directions, aligned successive focal
points and every variable switching, the first-return map to a wall either sends every point to
the threshold intersection or has a unique attracting fixed point, a stable limit cycle. The
fixed-point theorem for monotone concave maps that the proof applies, due to H. L. Smith, is
stated as well.

## References

* Etienne Farcot and Jean-Luc Gouzé, *Limit cycles in piecewise-affine gene network models with
  multiple interaction loops*, International Journal of Systems Science 41 (2010), 119–130;
  preprint arXiv:0903.1969 (2009), Theorem 1 and Theorem 2.
* H. L. Smith, *Cooperative systems of differential equations with concave nonlinearities*,
  Nonlinear Analysis 10 (1986), 1037–1052.
-/

namespace Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork

open Filter Topology

@[expose] public noncomputable section

/-- **Unique stable limit cycle of an aligned periodic domain sequence** (Farcot and Gouzé,
Theorem 2). Let `N` be a Glass network and `a⁰, …, a^{ℓ-1}` (`ℓ ≥ 1`, indices modulo `ℓ`) a
sequence of regular domains visited periodically by the flow: each `aⁱ` has the unique exit
direction `sᵢ` (`hexit`), `aⁱ⁺¹` is the neighbour of `aⁱ` across that facet (`hcross`), and the
wall `Wⁱ = aⁱ ∩ aⁱ⁺¹` between them is transparent (`htransparent`). Suppose that successive
focal points are aligned, `φⱼ(aⁱ⁺¹) = φⱼ(aⁱ)` for every `j ≠ sᵢ₊₁` (Assumption 1, `haligned`), and
that every variable switches at least once along the sequence (`hswitch`). Let
`T = T⁽ℓ⁾ ∘ ⋯ ∘ T⁽¹⁾ : W⁰ → W⁰` be the first-return map built from the explicit transition maps.
Then there is a sign vector `σ`, nonzero in every direction `j ≠ s₀`, such that `T` maps all of
`W⁰` into the zone `Z₀(σ) = {x ∈ W⁰ | sign(φⱼ(a⁰) - xⱼ) = σⱼ for j ≠ s₀}` (Proposition 3), and:

* if every direction is crossed at a single threshold value, let `0` be the common point of the
  walls (`commonPoint`, whose coordinates are the crossed thresholds) and `λ` the spectral radius
  of the Jacobian of `T` on `W⁰` at `0`. If `λ ≤ 1`, then `Tᵏ x → 0` for every `x ∈ W⁰`. If
  `λ > 1`, then `T` has a unique fixed point `q` in `W⁰ \ {0}`; it lies in the interior of
  `Z₀(σ)` relative to the hyperplane of `W⁰`, and `Tᵏ x → q` for every `x ∈ W⁰ \ {0}`;
* if some direction is crossed at two distinct threshold values, the second of these conclusions
  holds with `0` the corner of `W⁰` in `Z₀(σ)` (`corner σ`), whatever `λ` is.

The source identifies fixed points of `T` with periodic trajectories of the network through the
sequence (Section 2.2), so the second conclusion is its unique limit cycle through the sequence,
attracting every trajectory through `W⁰` except the one through `0`.

The source states the alternative in both cases, taking `0` to be that corner when two thresholds
are crossed in one direction. There `T` maps `W⁰` into its interior (Proposition 2), so the
corner is not a fixed point, and the proof obtains the second conclusion from the second case of
Smith's theorem whatever `λ` is; the statement follows that proof and keeps the alternative for
the case in which `0` is a fixed point.

Source: Etienne Farcot and Jean-Luc Gouzé, *Limit cycles in piecewise-affine gene network models
with multiple interaction loops*, International Journal of Systems Science 41 (2010), 119–130;
arXiv:0903.1969, Theorem 2, with Assumption 1 and Propositions 2 and 3 (Section 3).
-/
public theorem_wanted GlassNetwork.DomainCycle.unique_stable_limit_cycle_of_aligned
    {n ℓ : ℕ} [NeZero ℓ] {N : GlassNetwork n} (C : N.DomainCycle ℓ)
    (hexit : ∀ i, N.exitDirections (C.a i) = {C.s i})
    (hcross : ∀ i, N.CrossesInto (C.a i) (C.a (i + 1)) (C.s i))
    (htransparent : ∀ i, N.IsTransparentWall (C.a i) (C.a (i + 1)) (C.s i))
    (haligned : ∀ i j, j ≠ C.s (i + 1) → N.focal (C.a (i + 1)) j = N.focal (C.a i) j)
    (hswitch : ∀ j, ∃ i, C.s i = j) :
    ∃ σ : Fin n → SignType, (∀ j, j ≠ C.s 0 → σ j ≠ 0) ∧
      (∀ x ∈ C.wall 0, C.returnMap x ∈ C.zone σ) ∧
      (¬ C.TwoThresholdsCrossed →
        (spectralRadius ℂ ((C.wallJacobian C.commonPoint).map (algebraMap ℝ ℂ)) ≤ 1 →
          ∀ x ∈ C.wall 0, Tendsto (fun k => C.returnMap^[k] x) atTop (𝓝 C.commonPoint)) ∧
        (1 < spectralRadius ℂ ((C.wallJacobian C.commonPoint).map (algebraMap ℝ ℂ)) →
          C.HasUniqueAttractingFixedPoint σ C.commonPoint)) ∧
      (C.TwoThresholdsCrossed → C.HasUniqueAttractingFixedPoint σ (C.corner σ))

/-- **Fixed points of monotone concave maps** (H. L. Smith, as quoted by Farcot and Gouzé,
Theorem 1). Let `p ∈ ℝᵐ` have positive coordinates, and let `T` map the box `[0, p]` into
itself, be continuous on `[0, p]` and continuously differentiable on the open box `(0, p)`, with
Jacobian `DT(x)` tending to a matrix `D₀` as `x → 0` within `(0, p)`. Suppose that `DT(x)` has
all entries positive for `x ∈ (0, p)` (monotonicity, (M)); that `DT(y) ≤ DT(x)` entrywise and
`DT(y) ≠ DT(x)` whenever `x, y ∈ (0, p)` and `xᵢ < yᵢ` for every `i` (concavity, (C)); and that
`(T p)ᵢ < pᵢ` for every `i`.

* If `T 0 = 0`, let `λ` be the spectral radius of `D₀`. If `λ ≤ 1`, then `Tᵏ x → 0` for every
  `x ∈ [0, p]`. If `λ > 1`, then `T` has a unique fixed point `q` in `[0, p] \ {0}`; it lies in
  `(0, p)`, and `Tᵏ x → q` for every `x ∈ [0, p] \ {0}`.
* If `T 0 ≠ 0`, then `T` has a unique fixed point `q` in `[0, p]`; it lies in `(0, p)`, and
  `Tᵏ x → q` for every `x ∈ [0, p]`.

Only the values of `T` on `[0, p]` enter, and its derivative only on `(0, p)`. The source's
`T 0 ≩ 0` is `T 0 ≠ 0` here, since `T 0 ∈ [0, p]`.

Source: Farcot and Gouzé, arXiv:0903.1969, Theorem 1, quoting H. L. Smith, *Cooperative systems of
differential equations with concave nonlinearities*, Nonlinear Analysis 10 (1986), 1037–1052.
-/
public theorem_wanted monotone_concave_map_fixed_point_dichotomy {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 < p i) (T : (Fin m → ℝ) → (Fin m → ℝ))
    (hmaps : Set.MapsTo T (Set.Icc 0 p) (Set.Icc 0 p)) (hcont : ContinuousOn T (Set.Icc 0 p))
    (hC1 : ContDiffOn ℝ 1 T (Set.univ.pi fun i => Set.Ioo 0 (p i)))
    (D₀ : Matrix (Fin m) (Fin m) ℝ)
    (hD₀ : Tendsto (MetaMathlibExt.jacobianMatrix T)
      (𝓝[Set.univ.pi fun i => Set.Ioo 0 (p i)] 0) (𝓝 D₀))
    (hmono : ∀ x ∈ Set.univ.pi (fun i => Set.Ioo 0 (p i)), ∀ i j,
      0 < MetaMathlibExt.jacobianMatrix T x i j)
    (hconcave : ∀ x ∈ Set.univ.pi (fun i => Set.Ioo 0 (p i)),
      ∀ y ∈ Set.univ.pi (fun i => Set.Ioo 0 (p i)), (∀ i, x i < y i) →
        (∀ i j, MetaMathlibExt.jacobianMatrix T y i j ≤ MetaMathlibExt.jacobianMatrix T x i j) ∧
          MetaMathlibExt.jacobianMatrix T y ≠ MetaMathlibExt.jacobianMatrix T x)
    (hTp : ∀ i, T p i < p i) :
    (T 0 = 0 →
      (spectralRadius ℂ (D₀.map (algebraMap ℝ ℂ)) ≤ 1 →
        ∀ x ∈ Set.Icc 0 p, Tendsto (fun k => T^[k] x) atTop (𝓝 0)) ∧
      (1 < spectralRadius ℂ (D₀.map (algebraMap ℝ ℂ)) →
        ∃ q ∈ Set.univ.pi (fun i => Set.Ioo 0 (p i)), T q = q ∧
          (∀ q' ∈ Set.Icc 0 p, q' ≠ 0 → T q' = q' → q' = q) ∧
          ∀ x ∈ Set.Icc 0 p, x ≠ 0 → Tendsto (fun k => T^[k] x) atTop (𝓝 q))) ∧
    (T 0 ≠ 0 →
      ∃ q ∈ Set.univ.pi (fun i => Set.Ioo 0 (p i)), T q = q ∧
        (∀ q' ∈ Set.Icc 0 p, T q' = q' → q' = q) ∧
        ∀ x ∈ Set.Icc 0 p, Tendsto (fun k => T^[k] x) atTop (𝓝 q))

end

end Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork
