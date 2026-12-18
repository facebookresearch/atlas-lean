/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.UniformSPPLinearStability
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Order.Bounds.Basic

/-! # Linear stability of a uniform self-propelled particle density -/

@[expose] public section

namespace WantedExt.Biology.UniformSPPLinearStabilityWanted

open MeasureTheory Filter Laplacian
open StrongTetherObstacleDensityWanted
open Domains.Biology.PatternFormation.UniformSPPLinearStability
open scoped FourierTransform Convolution Topology

/-- **Solutions of the linearized SPP–obstacle system.** `linearizedResidual` of `u`, with `v` the
obstacle variation of `u` for the chosen closure, vanishes at every `(x, t)`. -/
def SolvesLinearized (secondOrder noiseless : Bool)
    (ρ₀ ζ c₁ η γ μ δ : ℝ) (φ : Space 1 → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, linearizedResidual ρ₀ ζ c₁ μ φ u
    (obstacleVariation secondOrder noiseless ρ₀ η γ δ φ u) x t = 0

/-- **Linear stability of the constant state.** Every plane wave `planeWave 1 k α` with `k ∈ K`, `k
≠ 0`, that solves the linearized system has `Re α < 0`. -/
def LinearlyStable (K : Set ℝ) (secondOrder noiseless : Bool)
    (ρ₀ ζ c₁ η γ μ δ : ℝ) (φ : Space 1 → ℝ) : Prop :=
  ∀ k ∈ K, k ≠ 0 → ∀ α : ℂ,
    SolvesLinearized secondOrder noiseless ρ₀ ζ c₁ η γ μ δ φ (planeWave 1 k α) →
      α.re < 0

/-- **Linear stability of a uniform SPP density among obstacles.** Linearize the
one-dimensional SPP equation in `sppResidual` at the constant `ρ₀`, substituting the
prerequisite's `noisyApproximation` or `noiselessApproximation`. The first variation
is the equation in `linearizedResidual`, and a nonzero plane wave solves it exactly
at the stated dispersion relation. The obstacle variation explicitly produces the
second-order memory multiplier `ρ₀γ²k⁴φ̂(k)²/(ζη)`; first order removes the `γ²` terms.
The source's dispersion relation (34) has `k²` in place of `k⁴` in this multiplier; `k⁴` is what
substituting the source's own `ρ̂_f` into its equation for `ρ̂_g` gives, and is derived here.
The quadratic spatial correction has zero first variation at the constant state.
No unproved prerequisite result is assumed.

The real kernel is even and integrable in the coordinate `x ↦ single 0 x`.
The Fourier normalization is `φ̂(k) = ∫ exp(-ikx) φ(x) dx`. In the periodic case,
whole-line convolution on periodic perturbations represents convolution with the
periodized kernel, and the wave numbers are `2πℤ`. All of `ρ₀, ζ, η, γ, μ, δ` are
positive. First variations and differential equations are pointwise on space-time;
complexification means varying real and imaginary components separately.

Stability means strict decay of each nonzero allowed mode, excluding the conserved
zero mode. The noisy weight attains a finite maximum on both wave-number sets:
its continuity and decay at infinity follow from integrability and the
Riemann–Lebesgue lemma, and it is nonnegative with value zero at the origin.
Only the noiseless maximum clauses require an attainment hypothesis, since
integrability alone does not control the factor `k²`. Equality at the threshold
has a nonzero neutral mode. Nonnegative memory changes the growth rates but not
the stability criterion. Noise reduces the weight; its right-sided zero-noise
limit yields the noiseless growth rates and stability criteria at both orders.
The noisy maxima and their critical self-repulsion values converge to the finite
noiseless supremum and its scaled value, when that supremum exists; both diverge
to infinity when the noiseless weight is unbounded above.

Source: P. Aceves-Sanchez, P. Degond, E. E. Keaveny, A. Manhart,
S. Merino-Aceituno and D. Peurichard, "Large-scale dynamics of self-propelled particles
moving through obstacles: model derivation and pattern formation", Bulletin of Mathematical
Biology 82 (2020), 129, Proposition 1(i–ii) and Corollary 2,
https://doi.org/10.1007/s11538-020-00805-z. -/
public theorem_wanted uniform_spp_linear_stability
    (periodic : Bool) (φ : Space 1 → ℝ)
    (hφ : Integrable (fun x : ℝ => φ (EuclideanSpace.single 0 x)))
    (hφeven : ∀ x, φ (-x) = φ x)
    (ρ₀ ζ c₁ η γ μ δ : ℝ)
    (hρ₀ : 0 < ρ₀) (hζ : 0 < ζ) (hη : 0 < η)
    (hγ : 0 < γ) (hμ : 0 < μ) (hδ : 0 < δ) :
    let K := waveNumbers periodic
    let φhat := fun k => (kernelFourier φ k).re
    let Wδ := noisyWeight δ φhat
    let W₀ := noiselessWeight φhat
    let D := fun order => memoryMultiplier order ρ₀ ζ η γ φhat
    let W := fun noiseless : Bool => if noiseless then W₀ else Wδ
    let α := fun order noiseless => modeGrowth ρ₀ ζ c₁ η γ μ (W noiseless) (D order)
    let stable := fun order noiseless =>
      LinearlyStable K order noiseless ρ₀ ζ c₁ η γ μ δ φ
    (∀ k : ℝ, kernelFourier φ k =
      ∫ x : ℝ, Complex.exp (-Complex.I * (k * x : ℝ)) *
        (φ (EuclideanSpace.single 0 x) : ℂ)) ∧
    (∀ k : ℝ, (kernelFourier φ k).im = 0) ∧
    (∀ (order noiseless : Bool) (k : ℝ) (ρ β : ℂ) (x t : ℝ),
      firstVariation (fun q => sppResidual ζ c₁ μ φ
        (obstacleClosure order noiseless η γ δ φ q) q)
        ρ₀ (planeWave ρ k β) x t =
      linearizedResidual ρ₀ ζ c₁ μ φ (planeWave ρ k β)
        (obstacleVariation order noiseless ρ₀ η γ δ φ (planeWave ρ k β)) x t) ∧
    (∀ (order noiseless : Bool) (k : ℝ) (ρ β : ℂ) (x t : ℝ),
      obstacleVariation order noiseless ρ₀ η γ δ φ (planeWave ρ k β) x t =
        ((if noiseless then (-γ / η * k ^ 2 * φhat k : ℝ)
          else (-γ / (η * δ) * (1 - Real.exp (-δ * k ^ 2)) * φhat k : ℝ)) +
          (if order then (γ ^ 2 / η * k ^ 2 * φhat k : ℝ) * β else 0)) *
            planeWave ρ k β x t) ∧
    (∀ (order noiseless : Bool) (k : ℝ) (ρ β : ℂ), ρ ≠ 0 →
      (SolvesLinearized order noiseless ρ₀ ζ c₁ η γ μ δ φ (planeWave ρ k β) ↔
        β = α order noiseless k)) ∧
    (∀ k : ℝ, D true k = ρ₀ * γ ^ 2 / (ζ * η) * k ^ 4 * φhat k ^ 2 ∧
      0 ≤ D true k ∧ D false k = 0) ∧
    (∀ (order noiseless : Bool) (k : ℝ),
      (α order noiseless k).re =
        (ρ₀ / ζ * k ^ 2 * (γ / η * W noiseless k - μ)) / (1 + D order k) ∧
      (α order noiseless k).im = -k * c₁ / (1 + D order k)) ∧
    (∀ order noiseless : Bool, α order noiseless 0 = 0) ∧
    (∃ mδ : ℝ, IsGreatest (Wδ '' K) mδ) ∧
    (∀ (mδ : ℝ), IsGreatest (Wδ '' K) mδ →
      (∀ order : Bool, (stable order false ↔ mδ < μ * η / γ) ∧
        (mδ = μ * η / γ → ∃ k ∈ K, k ≠ 0 ∧
          SolvesLinearized order false ρ₀ ζ c₁ η γ μ δ φ
            (planeWave 1 k (α order false k)) ∧ (α order false k).re = 0))) ∧
    (∀ noiseless : Bool, stable true noiseless ↔ stable false noiseless) ∧
    (∀ k : ℝ, (1 - Real.exp (-δ * k ^ 2)) / δ ≤ k ^ 2 ∧ Wδ k ≤ W₀ k) ∧
    (∀ k : ℝ, Tendsto (fun ε : ℝ => noisyWeight ε φhat k)
      (𝓝[Set.Ioi 0] 0) (𝓝 (W₀ k)) ∧
      (∀ order : Bool, Tendsto (fun ε : ℝ => modeGrowth ρ₀ ζ c₁ η γ μ
        (noisyWeight ε φhat) (D order) k)
        (𝓝[Set.Ioi 0] 0) (𝓝 (α order true k)))) ∧
    (∀ M : ℝ, IsLUB (W₀ '' K) M →
      Tendsto (fun ε : ℝ => sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) (𝓝 M) ∧
      Tendsto (fun ε : ℝ => γ / η * sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) (𝓝 (γ / η * M))) ∧
    (¬ BddAbove (W₀ '' K) →
      Tendsto (fun ε : ℝ => sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) atTop ∧
      Tendsto (fun ε : ℝ => γ / η * sSup (noisyWeight ε φhat '' K))
        (𝓝[Set.Ioi 0] 0) atTop) ∧
    (∀ k : ℝ, (α false true k).re =
      ρ₀ * k ^ 2 / ζ * (γ / η * (k * φhat k) ^ 2 - μ)) ∧
    (∀ (m₀ : ℝ), IsGreatest (W₀ '' K) m₀ →
      (∀ order : Bool, (stable order true ↔ m₀ < μ * η / γ) ∧
        (m₀ = μ * η / γ → ∃ k ∈ K, k ≠ 0 ∧
          SolvesLinearized order true ρ₀ ζ c₁ η γ μ δ φ
            (planeWave 1 k (α order true k)) ∧ (α order true k).re = 0))) ∧
    (∀ order : Bool, stable order true → stable true false ∧ stable false false)

end WantedExt.Biology.UniformSPPLinearStabilityWanted
