/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Identifying incidence weights in a diffusive SIR model

Mehdaoui and Tilioua write the incidence of a diffusive SIR model as a convex combination
`∑ᵢ θᵢ fᵢ(S, I)` of candidate incidence functions `f₁, …, f_m` and fit the weights `θ` to observed
susceptible and infected densities by regularized least squares. On a smooth bounded domain
`Ω ⊂ ℝᴺ`, `N ∈ {1, 2, 3}`, with `Q = Ω × (0, T)`, the state `(S, I, R)` solves, with homogeneous
Neumann conditions and initial data `(S₀, I₀, R₀)`,

  `S_t - d₁ ΔS = -∑ᵢ θᵢ fᵢ(S, I)`,
  `I_t - d₂ ΔI = ∑ᵢ θᵢ fᵢ(S, I) - γ I`,
  `R_t - d₃ ΔR = γ I`,

and the weights range over the simplex `U_ad = {θ ∈ ℝᵐ : θᵢ ≥ 0, ∑ᵢ θᵢ = 1}`, which is
`MathlibExt.Analysis.Convex.ConstrainedOptimization.simplex m`. The cost is
`J(θ) = ∫_Q |S_θ - S^ob|² + ∫_Q |I_θ - I^ob|² + σ/2 ‖θ‖²` with the Euclidean norm of `ℝᵐ`.

This module defines

* `Model`, its data, and `Model.Assumptions`: the smooth bounded domain, `N ∈ {1, 2, 3}`, `T > 0`,
  `d₁, d₂, d₃, γ > 0`, the candidate incidence functions `fᵢ` (nonnegative and `C¹` on
  `[0, ∞)²`, vanishing when `S = 0` or `I = 0`) and the nonnegative Neumann-`H²` initial data;
* `incidence`: the mixed incidence `∑ᵢ θᵢ fᵢ(S, I)`;
* `Model.IsStrongSolution`: strong solutions of the state system for a weight vector `θ`;
* `Model.cost`: the regularized least-squares cost `J`;

and proves that the mixed incidence is nonnegative for weights in the simplex and that the cost
is nonnegative when `σ ≥ 0`.

## Conventions

* Space is `ℝᴺ = EuclideanSpace ℝ (Fin N)`; functions on `Q` are plain functions on `ℝᴺ × ℝ`,
  with `t` the second coordinate.
* The incidence functions are functions `ℝ × ℝ → ℝ`; only their values on `[0, ∞)²` are
  constrained, and a strong solution keeps `S, I ≥ 0` almost everywhere in `Q`.
* Weak derivatives are those of `MathlibExt.Analysis.PDE.NeumannCylinder`: a strong solution has
  time derivatives in `L²(Q)` with the initial values, spatial weak partial derivatives in `L²(Q)`
  and Neumann Laplacians in `L²(Q)`, lies in `L^∞(Q)`, and the equations hold almost everywhere
  in `Q`. The homogeneous Neumann conditions enter through the Neumann identity of
  `HasNeumannLaplacian`, and the Neumann-`H²` initial data through `MemNeumannH2`.
* `‖θ‖²` is written `∑ᵢ θᵢ²`, the squared Euclidean norm (the norm Mathlib puts on `Fin m → ℝ`
  is the sup norm).
* Integrals are Lebesgue integrals, `0` for a non-integrable integrand.

## References

* M. Mehdaoui and M. Tilioua, "A note on quantifying the contributions of incidence functions in
  spatio-temporal epidemic models", arXiv:2509.09301 (2025),
  <https://doi.org/10.48550/arXiv.2509.09301>, problem formulation and Section 3. Published
  version: Acta Biotheoretica 74 (2026), 1, <https://doi.org/10.1007/s10441-025-09512-5>.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

@[expose] public section

namespace Domains.Biology.Epidemiology.IncidenceWeightIdentification

open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.Convex.ConstrainedOptimization (simplex)

/-- **Mixed incidence.** For candidate incidence functions `f₁, …, f_m` and weights
`θ ∈ ℝᵐ`, the incidence `∑ᵢ θᵢ fᵢ(S, I)` at the densities `(S, I)`.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation (the convex mixture
of incidence functions). -/
def incidence {m : ℕ} (f : Fin m → ℝ × ℝ → ℝ) (θ : Fin m → ℝ) (S I : ℝ) : ℝ :=
  ∑ i, θ i * f i (S, I)

/-- **Data of the diffusive SIR model with mixed incidence.** The domain `Ω ⊆ ℝᴺ`, the final time
`T`, the diffusion rates `d₁, d₂, d₃` of `S, I, R`, the recovery rate `γ`, the candidate incidence
functions `f₁, …, f_m : ℝ × ℝ → ℝ` and the initial data `S₀, I₀, R₀`. Their conditions are
`Model.Assumptions`.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation. -/
structure Model (N m : ℕ) where
  /-- The spatial domain `Ω ⊆ ℝᴺ`. -/
  Ω : Set (E N)
  /-- The final time `T`. -/
  T : ℝ
  /-- The diffusion rate `d₁` of the susceptible density `S`. -/
  d₁ : ℝ
  /-- The diffusion rate `d₂` of the infected density `I`. -/
  d₂ : ℝ
  /-- The diffusion rate `d₃` of the recovered density `R`. -/
  d₃ : ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The candidate incidence functions `f₁, …, f_m`, evaluated at `(S, I)`. -/
  f : Fin m → ℝ × ℝ → ℝ
  /-- The initial susceptible density `S₀`. -/
  S₀ : E N → ℝ
  /-- The initial infected density `I₀`. -/
  I₀ : E N → ℝ
  /-- The initial recovered density `R₀`. -/
  R₀ : E N → ℝ

namespace Model

variable {N m : ℕ} (M : Model N m)

/-- **Space-time cylinder of the diffusive SIR model.** `Q = Ω × (0, T)`.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation (`Q_T`). -/
def Q : Set (E N × ℝ) := cylinder M.Ω M.T

/-- **Assumptions of the diffusive SIR model with mixed incidence.** `N ∈ {1, 2, 3}`, `Ω ⊂ ℝᴺ`
is a smooth bounded domain and `T > 0`; the diffusion rates `d₁, d₂, d₃` and the recovery rate
`γ` are positive; every candidate incidence function `fᵢ` is nonnegative and continuously
differentiable on `[0, ∞)²` (`ContDiffOn ℝ 1` on `[0, ∞) ×ˢ [0, ∞)`), with `fᵢ(0, I) = 0` and
`fᵢ(S, 0) = 0` for all `S, I ≥ 0`; and the initial data `S₀, I₀, R₀` satisfy the Neumann-`H²`
condition (`MemNeumannH2`) and are nonnegative almost everywhere in `Ω`.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation. -/
structure Assumptions : Prop where
  /-- `N ≥ 1`. -/
  one_le_dim : 1 ≤ N
  /-- `N ≤ 3`. -/
  dim_le_three : N ≤ 3
  /-- `Ω` is a smooth bounded domain of `ℝᴺ`. -/
  domain : IsSmoothBoundedDomain M.Ω
  /-- The final time is positive. -/
  T_pos : 0 < M.T
  /-- `d₁ > 0`. -/
  d₁_pos : 0 < M.d₁
  /-- `d₂ > 0`. -/
  d₂_pos : 0 < M.d₂
  /-- `d₃ > 0`. -/
  d₃_pos : 0 < M.d₃
  /-- `γ > 0`. -/
  γ_pos : 0 < M.γ
  /-- Each `fᵢ` is continuously differentiable on `[0, ∞)²`. -/
  f_contDiffOn : ∀ i, ContDiffOn ℝ 1 (M.f i) (Ici 0 ×ˢ Ici 0)
  /-- Each `fᵢ` is nonnegative on `[0, ∞)²`. -/
  f_nonneg : ∀ i (S I : ℝ), 0 ≤ S → 0 ≤ I → 0 ≤ M.f i (S, I)
  /-- `fᵢ(0, I) = 0` for every `I ≥ 0`. -/
  f_zero_left : ∀ i (I : ℝ), 0 ≤ I → M.f i (0, I) = 0
  /-- `fᵢ(S, 0) = 0` for every `S ≥ 0`. -/
  f_zero_right : ∀ i (S : ℝ), 0 ≤ S → M.f i (S, 0) = 0
  /-- `S₀` satisfies the Neumann-`H²` condition. -/
  S₀_memNeumannH2 : MemNeumannH2 M.Ω M.S₀
  /-- `I₀` satisfies the Neumann-`H²` condition. -/
  I₀_memNeumannH2 : MemNeumannH2 M.Ω M.I₀
  /-- `R₀` satisfies the Neumann-`H²` condition. -/
  R₀_memNeumannH2 : MemNeumannH2 M.Ω M.R₀
  /-- `S₀ ≥ 0` almost everywhere in `Ω`. -/
  S₀_nonneg : ∀ᵐ x ∂(volume.restrict M.Ω), 0 ≤ M.S₀ x
  /-- `I₀ ≥ 0` almost everywhere in `Ω`. -/
  I₀_nonneg : ∀ᵐ x ∂(volume.restrict M.Ω), 0 ≤ M.I₀ x
  /-- `R₀ ≥ 0` almost everywhere in `Ω`. -/
  R₀_nonneg : ∀ᵐ x ∂(volume.restrict M.Ω), 0 ≤ M.R₀ x

/-- **Strong solution of the diffusive SIR model with mixed incidence.** `(S, I, R)` is a strong
solution for the weights `θ` if there are time derivatives `S_t, I_t, R_t`, spatial weak partial
derivatives and Neumann Laplacians `L_S, L_I, L_R` (`HasWeakTimeDerivInitial` with the initial
data `S₀, I₀, R₀`, `HasNeumannLaplacian`) such that almost everywhere in `Q`
`S_t - d₁ L_S = -∑ᵢ θᵢ fᵢ(S, I)`,
`I_t - d₂ L_I = ∑ᵢ θᵢ fᵢ(S, I) - γ I`,
`R_t - d₃ L_R = γ I`,
and moreover `S, I, R ∈ L^∞(Q)` and `S, I ≥ 0` almost everywhere in `Q`. The homogeneous Neumann
conditions enter through the Neumann identity of `HasNeumannLaplacian`.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation (the state system,
its strong solutions and their `L^∞(Q_T)` bound). -/
def IsStrongSolution (θ : Fin m → ℝ) (S I R : E N × ℝ → ℝ) : Prop :=
  (∃ St It Rt LS LI LR : E N × ℝ → ℝ, ∃ DS DI DR : Fin N → E N × ℝ → ℝ,
    HasWeakTimeDerivInitial M.Ω M.T S St M.S₀ ∧ HasWeakTimeDerivInitial M.Ω M.T I It M.I₀ ∧
    HasWeakTimeDerivInitial M.Ω M.T R Rt M.R₀ ∧ HasNeumannLaplacian M.Ω M.T S DS LS ∧
    HasNeumannLaplacian M.Ω M.T I DI LI ∧ HasNeumannLaplacian M.Ω M.T R DR LR ∧
    ∀ᵐ z ∂(volume.restrict M.Q),
      St z - M.d₁ * LS z = -incidence M.f θ (S z) (I z) ∧
      It z - M.d₂ * LI z = incidence M.f θ (S z) (I z) - M.γ * I z ∧
      Rt z - M.d₃ * LR z = M.γ * I z) ∧
  MemLp S ⊤ (volume.restrict M.Q) ∧ MemLp I ⊤ (volume.restrict M.Q) ∧
  MemLp R ⊤ (volume.restrict M.Q) ∧ ∀ᵐ z ∂(volume.restrict M.Q), 0 ≤ S z ∧ 0 ≤ I z

/-- **Regularized least-squares cost.** For observations `S^ob, I^ob`, a regularization weight
`σ`, weights `θ` and densities `S, I`,
`J = ∫_Q (S - S^ob)² + ∫_Q (I - I^ob)² + σ/2 ∑ᵢ θᵢ²`,
where `∑ᵢ θᵢ²` is the squared Euclidean norm of `θ`. Evaluated at the state `(S_θ, I_θ)` of `θ`,
it is the cost `J(θ)` of the identification problem.

Source: M. Mehdaoui and M. Tilioua, arXiv:2509.09301, problem formulation (the cost
functional). -/
noncomputable def cost (Sob Iob : E N × ℝ → ℝ) (σ : ℝ) (θ : Fin m → ℝ) (S I : E N × ℝ → ℝ) :
    ℝ :=
  (∫ z in M.Q, (S z - Sob z) ^ 2) + (∫ z in M.Q, (I z - Iob z) ^ 2) + σ / 2 * ∑ i, θ i ^ 2

/-- **The mixed incidence is nonnegative.** Under `M.Assumptions`, for weights `θ` in the
simplex `simplex m` (`θᵢ ≥ 0`, `∑ᵢ θᵢ = 1`) and densities `S, I ≥ 0`, `∑ᵢ θᵢ fᵢ(S, I) ≥ 0`.

The incidence is the dot product of `θ` with `fun i => fᵢ(S, I)`, so this is Mathlib's
`dotProduct_nonneg_of_nonneg` applied to the nonnegativity of the weights and of the incidence
functions. -/
theorem incidence_nonneg {M : Model N m} (hM : M.Assumptions) {θ : Fin m → ℝ}
    (hθ : θ ∈ simplex m) {S I : ℝ} (hS : 0 ≤ S) (hI : 0 ≤ I) :
    0 ≤ incidence M.f θ S I :=
  dotProduct_nonneg_of_nonneg (v := θ) (w := fun i => M.f i (S, I)) hθ.1
    (fun i => hM.f_nonneg i S I hS hI)

/-- **The cost is nonnegative.** If `σ ≥ 0`, then
`∫_Q (S - S^ob)² + ∫_Q (I - I^ob)² + σ/2 ∑ᵢ θᵢ² ≥ 0` for all observations, weights and densities.

Derived here from the nonnegativity of each term. -/
theorem cost_nonneg (Sob Iob : E N × ℝ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (θ : Fin m → ℝ)
    (S I : E N × ℝ → ℝ) : 0 ≤ M.cost Sob Iob σ θ S I := by
  unfold cost
  have h1 : 0 ≤ ∫ z in M.Q, (S z - Sob z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ z in M.Q, (I z - Iob z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ σ / 2 * ∑ i, θ i ^ 2 :=
    mul_nonneg (div_nonneg hσ zero_le_two) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

end Model

end Domains.Biology.Epidemiology.IncidenceWeightIdentification
