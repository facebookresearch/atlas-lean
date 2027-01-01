/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.PoissonSpikeCountEncoding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.LogLinearSpikeCountCurvatureWanted

open Filter InnerProductSpace
open MathlibExt.Probability.Statistics.PoissonLikelihood
open scoped Topology RealInnerProductSpace

noncomputable def spikeMean {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (Δ : ι → ℝ)
    (β : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  fun i => Δ i * Real.exp ⟪x i, β⟫

noncomputable def spikeLogLik {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (Δ : ι → ℝ) (n : ι → ℕ)
    (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ((n i : ℝ) * ⟪x i, β⟫ - spikeMean x Δ β i)

/-- **Curvature of a log-linear spike-count likelihood.** For finitely many bins with features
`xᵢ ∈ ℝᵈ`, durations `Δᵢ > 0`, and natural counts `nᵢ` (zero allowed), put
`mᵢ(β) = Δᵢ exp(xᵢᵀ β)` and `ℓ(β) = ∑ᵢ (nᵢ xᵢᵀ β - mᵢ(β))`. The independent-Poisson
log-likelihood is `ℓ(β) + ∑ᵢ (nᵢ log Δᵢ - log(nᵢ!))`. Its gradient is
`∑ᵢ (nᵢ - mᵢ(β)) xᵢ`, and its Hessian is `-∑ᵢ mᵢ(β) xᵢ xᵢᵀ`, represented here by
Mathlib's rank-one operators. Along `t ↦ β + t v`, the second derivative at `0` is
`-∑ᵢ mᵢ(β) (xᵢᵀ v)² ≤ 0`. Thus `ℓ` is concave with no rank assumption; if the features span
`ℝᵈ`, that derivative is strictly negative for every nonzero `v`. A common orthogonal direction
leaves every predicted firing rate and expected count unchanged.

For the boundary example only, require at least one bin. With the sole feature `xᵢ = 1` and
all counts zero, `ℓ₀(b) = -∑ᵢ Δᵢ exp b` is strictly decreasing in `b`, has supremum `0`, and
tends to `0` as `b → -∞`, without a finite maximizer. The intercept design is injective, so
full rank does not ensure existence of a maximum. The general result allows an empty bin type
and `d = 0`.

Source: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), §10.2.1, Eqs. (10.21)–(10.24) and the concavity criterion,
https://neuronaldynamics.epfl.ch/online/Ch10.S2.html. The Hessian and intercept example specialize
the displayed likelihood to the exponential nonlinearity. -/
public theorem_wanted log_linear_spike_count_curvature
    (ι : Type*) [Fintype ι] (d : ℕ) (x : ι → EuclideanSpace ℝ (Fin d))
    (Δ : ι → ℝ) (hΔ : ∀ i, 0 < Δ i) (n : ι → ℕ) :
    (∀ β, poissonLogLik (spikeMean x Δ β) n = spikeLogLik x Δ n β +
      ∑ i, ((n i : ℝ) * Real.log (Δ i) - Real.log (Nat.factorial (n i)))) ∧
    (∀ β, HasGradientAt (spikeLogLik x Δ n)
      (∑ i, ((n i : ℝ) - spikeMean x Δ β i) • x i) β) ∧
    (∀ β, HasFDerivAt
      (fun b => ∑ i, ((n i : ℝ) - spikeMean x Δ b i) • x i)
      (-∑ i, spikeMean x Δ β i • rankOne ℝ (x i) (x i)) β) ∧
    (∀ β v, deriv^[2] (fun t : ℝ => spikeLogLik x Δ n (β + t • v)) 0 =
      -∑ i, spikeMean x Δ β i * ⟪x i, v⟫ ^ 2) ∧
    (∀ β v, deriv^[2] (fun t : ℝ => spikeLogLik x Δ n (β + t • v)) 0 ≤ 0) ∧
    ConcaveOn ℝ Set.univ (spikeLogLik x Δ n) ∧
    (Submodule.span ℝ (Set.range x) = ⊤ →
      ∀ β v, v ≠ 0 → deriv^[2] (fun t : ℝ => spikeLogLik x Δ n (β + t • v)) 0 < 0) ∧
    (∀ v, (∀ i, ⟪x i, v⟫ = 0) → ∀ β (t : ℝ) i,
      Real.exp ⟪x i, β + t • v⟫ = Real.exp ⟪x i, β⟫ ∧
      spikeMean x Δ (β + t • v) i = spikeMean x Δ β i) ∧
    (Nonempty ι →
      let ℓ₀ : ℝ → ℝ := fun b => -∑ i, Δ i * Real.exp b
      (∀ b, spikeLogLik
        (fun _ : ι => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) Δ (fun _ => 0)
        (WithLp.toLp 2 (fun _ : Fin 1 => b)) = ℓ₀ b) ∧
      Function.Injective (fun b : ℝ => fun _ : ι => b) ∧
      StrictAnti ℓ₀ ∧ IsLUB (Set.range ℓ₀) 0 ∧ Tendsto ℓ₀ atBot (𝓝 0) ∧
      ∀ b, ¬ IsMaxOn ℓ₀ Set.univ b)

end WantedExt.Biology.LogLinearSpikeCountCurvatureWanted
