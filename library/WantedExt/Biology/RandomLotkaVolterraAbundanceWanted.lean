/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.RandomLotkaVolterraAbundance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.Distributions.WishartTrace
public import MathlibExt.Probability.GaussianBetaEnsemble

/-!
# Equilibrium abundance laws for Gaussian random interactions

The two ensembles have different state equations, scales, and spectral edges. Matrix laws are
specified by pushforward, so independence is required of the growth rates and the interaction
matrix, not of a particular choice of Gaussian factors. No independence across sizes is assumed.

Sources: I. Akjouj, W. Hachem, M. Maïda and J. Najim, *Equilibria of large random Lotka–Volterra
systems with vanishing species: a mathematical approach*, Journal of Mathematical Biology 89
(2024), 61, https://doi.org/10.1007/s00285-024-02155-z; numbering from arXiv:2302.07820v2.
-/

@[expose] public section

noncomputable section

namespace LotkaVolterraAbundance

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open MathlibExt.Probability.BenArousGuionnetWanted (spectralEmpiricalMeasure)

/-- A forward trajectory for the matrix `A` and growth vector `r` starts at `u` and has
right-domain derivative `xᵢ(rᵢ + (Ax)ᵢ − xᵢ)` at every time in `[0,∞)`.
Its values at negative times are immaterial.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equation (1). -/
def IsTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r u : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  x 0 = u ∧ ∀ t ∈ Set.Ici 0, HasDerivWithinAt x (velocity A r (x t)) (Set.Ici 0) t

/-- For a real interaction matrix of spectral norm less than one and nonnegative growth vector,
each strictly positive initial value has a unique forward solution (uniqueness on `[0,∞)`).
It remains positive, tends to the non-invasible equilibrium and is Lyapunov stable there:
sufficiently close positive initial values stay within any prescribed positive tolerance.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, §§2.1, 3.3 and equation (1). -/
theorem_wanted globally_stable_equilibrium {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) : ‖A‖ < 1 → (∀ i, 0 ≤ r i) →
    (∀ u : Fin n → ℝ, (∀ i, 0 < u i) → ∃ x, IsTrajectory A r u x ∧
      (∀ y, IsTrajectory A r u y → Set.EqOn y x (Set.Ici 0)) ∧
      (∀ t ∈ Set.Ici 0, ∀ i, 0 < x t i) ∧ Tendsto x atTop (𝓝 (equilibrium A r))) ∧
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
      dist u (equilibrium A r) < η → ∀ x, IsTrajectory A r u x →
      ∀ t ∈ Set.Ici 0, dist (x t) (equilibrium A r) < ε

/-- The limiting growth law `μ` is supported on `[0,∞)`, is not the point mass at zero,
and has a finite second moment.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Assumption 1(ii). -/
def IsGrowthLaw (μ : ProbabilityMeasure ℝ) : Prop :=
  (∀ᵐ r ∂(μ : Measure ℝ), 0 ≤ r) ∧ (μ : Measure ℝ) ≠ Measure.dirac 0 ∧
    Integrable (fun r : ℝ => r ^ 2) (μ : Measure ℝ)

/-- For a nonnegative growth law distinct from the point mass at zero, with finite second
moment, and `κ > √2`, the GOE equations (5a–c) have exactly one solution with `δ > 1/√2`,
`s > 0`, `0 < γ < 1`. This parameter threshold is separate from the edge `κ > 2`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Theorem 1(i) and Remark 3. -/
theorem_wanted existsUnique_goe_parameters (μ : ProbabilityMeasure ℝ) (κ : ℝ) :
    IsGrowthLaw μ → Real.sqrt 2 < κ → ∃! p : ℝ × ℝ × ℝ, IsGOETriple μ κ p.1 p.2.1 p.2.2

/-- For a nonnegative growth law distinct from the point mass at zero, with finite second
moment, `c > 0`, and `κ > (1 + √(c/2))²`, equations (8a–c) have exactly one solution with
`δ > √(c/2)`, `s > 0`, `0 < γ < 1`. The empirical limit requires the larger spectral edge.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Assumption 1 and Theorem 2(i). -/
theorem_wanted existsUnique_wishart_parameters (μ : ProbabilityMeasure ℝ) (c κ : ℝ) :
    IsGrowthLaw μ → 0 < c → (1 + Real.sqrt (c / 2)) ^ 2 < κ →
      ∃! p : ℝ × ℝ × ℝ, IsWishartTriple μ c κ p.1 p.2.1 p.2.2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For dimensions `d k`, the random growth vector at each index is a measurable random
variable up to null sets, nonnegative almost surely, and independent of that interaction
matrix. Almost surely its coordinate empirical law tends to `μ` in Wasserstein-2.
The empirical measure in dimension zero is the point mass at zero.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Assumption 1. -/
def HasGrowthLimit (P : Measure Ω) (μ : ProbabilityMeasure ℝ) (d : ℕ → ℕ)
    (r : (k : ℕ) → Ω → Fin (d k) → ℝ) (A : (k : ℕ) → Ω → Matrix (Fin (d k)) (Fin (d k)) ℝ) :
    Prop :=
  (∀ k, AEMeasurable (r k) P ∧ (∀ᵐ ω ∂P, ∀ i, 0 ≤ r k ω i) ∧ IndepFun (r k) (A k) P) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k => wasserstein 2 (spectralEmpiricalMeasure (d k) (r k ω)) μ)
      atTop (𝓝 0)

/-- A family `X` of probability measures on `ℝ` is a random element of `𝒫₂(ℝ)` up to `P`-null
sets if every `X ω` has finite second moment and the resulting map to the finite-moment subtype
is almost everywhere measurable for the Borel σ-algebra of the Wasserstein-2 topology. The
latter topology is generated by balls of positive finite radius centered at finite-moment laws.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, §2.1 and Theorems 1(iii), 2(iii). -/
def IsRandomP2Law (P : Measure Ω) (X : Ω → ProbabilityMeasure ℝ) : Prop :=
  let S := {μ : ProbabilityMeasure ℝ // Integrable (fun x : ℝ => x ^ 2) (μ : Measure ℝ)}
  letI : TopologicalSpace S := TopologicalSpace.generateFrom
    {B | ∃ (ν : S) (ε : ℝ≥0), 0 < ε ∧ B = {η : S | wasserstein 2 η.1 ν.1 < (ε : ℝ≥0∞)}}
  letI : MeasurableSpace S := borel S
  ∃ hX : ∀ ω, Integrable (fun x : ℝ => x ^ 2) (X ω : Measure ℝ),
    AEMeasurable (fun ω => (⟨X ω, hX ω⟩ : S)) P

/-- Suppose `N = k+1`, `κ > 2` and the interaction at size `N` has law
`(X + Xᵀ)/(√2 κ √N)` for an iid standard normal square matrix `X`. On a common probability
space the growth vectors are nonnegative, independent of the respective interaction matrices,
and their empirical measures tend almost surely in Wasserstein-2 to a nonnegative law `μ ≠ δ₀`
with finite second moment. At every size the equilibrium empirical law is a `𝒫₂(ℝ)`-valued
random variable up to null sets. For the solution `(δ,s,γ)` of (5a–c) in the admissible range,
almost surely the spectral norm is eventually below one and the empirical equilibrium law
converges in Wasserstein-2 to the law of `(1 + γ/δ²)(sZ + R)₊` for independent standard
normal `Z` and `R ∼ μ`. The supremum of the limiting empirical averages of continuous
`[0,1]`-valued tests vanishing at zero is `γ`. This is not a survival-count limit.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Theorem 1(ii–iii), Remark 4. -/
theorem_wanted goe_equilibrium_abundance (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ProbabilityMeasure ℝ) (κ δ s γ : ℝ) (r : (k : ℕ) → Ω → Fin (k + 1) → ℝ)
    (A : (k : ℕ) → Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    IsGrowthLaw μ → 2 < κ → IsGOETriple μ κ δ s γ → HasGrowthLimit P μ (· + 1) r A →
    (∀ k, HasLaw (A k) ((Wishart.matrixLaw (k + 1) (k + 1) 1).map (fun X =>
      (Real.sqrt 2 * κ * Real.sqrt (k + 1))⁻¹ • (Matrix.of X + (Matrix.of X)ᵀ))) P) →
    (∀ k, IsRandomP2Law P (fun ω => spectralEmpiricalMeasure (k + 1)
      (equilibrium (A k ω) (r k ω)))) ∧
    ∀ᵐ ω ∂P, let x := fun k => equilibrium (A k ω) (r k ω)
      (∀ᶠ k in atTop, ‖A k ω‖ < 1) ∧
      Tendsto (fun k => wasserstein 2 (spectralEmpiricalMeasure (k + 1) (x k))
        (abundanceLaw (inputLaw μ s) (1 + γ / δ ^ 2))) atTop (𝓝 0) ∧
      IsLUB {v : ℝ | ∃ f : ℝ → ℝ, Continuous f ∧ (∀ y, f y ∈ Set.Icc 0 1) ∧ f 0 = 0 ∧
        Tendsto (fun k => (∑ i, f (x k i)) / (k + 1)) atTop (𝓝 v)} γ

/-- Suppose `Pₖ = k+1`, `Nₖ > 0`, `Nₖ/Pₖ → c > 0`, `κ > (1 + √c)²`, and each interaction
matrix has law `BᵀB/(κPₖ)` for a `Pₖ × Nₖ` iid standard normal matrix `B`. On a common
probability space the nonnegative growth vectors are independent of their respective matrices;
their empirical laws converge almost surely in Wasserstein-2 to a nonnegative law `μ ≠ δ₀`
with finite second moment. At each size the equilibrium empirical law is `𝒫₂(ℝ)`-valued
and measurable up to null sets. For the admissible solution `(δ,s,γ)` of (8a–c), almost surely
the spectral norm is eventually below one and the equilibrium empirical laws tend in
Wasserstein-2 to the law of `(1 + 1/δ)(sZ + R)₊` for independent standard normal `Z` and `R ∼ μ`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Assumptions 1, 4–6, Theorem 2. -/
theorem_wanted wishart_equilibrium_abundance (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : ProbabilityMeasure ℝ) (c κ δ s γ : ℝ) (N : ℕ → ℕ)
    (r : (k : ℕ) → Ω → Fin (N k) → ℝ) (A : (k : ℕ) → Ω → Matrix (Fin (N k)) (Fin (N k)) ℝ) :
    IsGrowthLaw μ → 0 < c → (∀ k, 0 < N k) →
    Tendsto (fun k => (N k : ℝ) / (k + 1)) atTop (𝓝 c) → (1 + Real.sqrt c) ^ 2 < κ →
    IsWishartTriple μ c κ δ s γ → HasGrowthLimit P μ N r A →
    (∀ k, HasLaw (A k) ((Wishart.matrixLaw (k + 1) (N k) 1).map (fun B =>
      (κ * (k + 1))⁻¹ • ((Matrix.of B)ᵀ * Matrix.of B))) P) →
    (∀ k, IsRandomP2Law P (fun ω => spectralEmpiricalMeasure (N k)
      (equilibrium (A k ω) (r k ω)))) ∧
    ∀ᵐ ω ∂P, (∀ᶠ k in atTop, ‖A k ω‖ < 1) ∧
      Tendsto (fun k => wasserstein 2 (spectralEmpiricalMeasure (N k) (equilibrium (A k ω) (r k ω)))
        (abundanceLaw (inputLaw μ s) (1 + 1 / δ))) atTop (𝓝 0)

end LotkaVolterraAbundance
