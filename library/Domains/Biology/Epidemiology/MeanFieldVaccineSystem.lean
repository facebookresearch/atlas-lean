/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.NonlocalChemotherapy
public import Domains.Biology.Epidemiology.MeanFieldVaccineControl
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The spatial SIRV system of the mean-field vaccine distribution problem

Lee, Liu, Li and Osher (2021) model vaccine distribution on a bounded domain `Ω ⊆ ℝᵈ` by the
densities `ρ_S, ρ_I, ρ_R` of the susceptible, infected and recovered compartments and the
density `ρ_V` of vaccines, each moving with a momentum `m = ρ v`. The momenta and the vaccine
production rate `f` are the planner's controls. Infection acts through a kernel,
`(K * ρ)(x) = ∫_Ω K(x, y) ρ(y) dy`, and the susceptible, infected and recovered compartments also
diffuse; the vaccines do not. Their system (2.3) is

* `∂ₜρ_S + ∇·m_S = -β ρ_S (K * ρ_I) + (η_S²/2) Δρ_S - θ₁ ρ_V ρ_S`,
* `∂ₜρ_I + ∇·m_I = β ρ_S (K * ρ_I) - γ ρ_I + (η_I²/2) Δρ_I`,
* `∂ₜρ_R + ∇·m_R = γ ρ_I + (η_R²/2) Δρ_R + θ₁ ρ_V ρ_S`,

on `(0, T) × Ω`, with vaccines produced at the rate `f` and consumed while they are produced,
`∂ₜρ_V = f - θ₂ ρ_V ρ_S` on `(0, T') × Ω`, and then delivered,
`∂ₜρ_V + ∇·m_V = -θ₂ ρ_V ρ_S` on `[T', T) × Ω`, under Neumann boundary conditions and from
given initial densities.

`IsSIRVSolution` states that system classically: the three epidemic densities are differentiable
in time on `(0, T)`, the vaccine density is continuous at the switch `T'` and differentiable in
time on the two open phases `(0, T')` and `(T', T)`, and each density is twice continuously
differentiable in space. The time derivative is a `HasDerivAt`, the
divergence is the trace of the derivative of the momentum field, the Laplacian is the sum of the
unmixed second partial derivatives, no flux crosses the boundary, and the initial densities are
the model's. The control is the tuple of the four momenta together with the production rate,
which is nonnegative while vaccines are produced, as the codomain of `f` in §2.2 and the
constraints (2.9) require. Only that nonnegativity of (2.9) is modelled here: its upper bound on
production, its restriction to a factory region and its cap on vaccine concentration are left to
the penalties, which take values in `ℝ≥0∞` so that the indicators of (2.10) are expressible.
`Model.cost` is the planner's cost (2.8), and `Model.IsOptimalControl` states optimality for this
relaxed problem, with nonnegative production and the supplied penalties: a control that attains the
least cost among those whose state solves the system. With zero penalties no capacity or factory
condition is enforced.

`conserves_population` is the pointwise consequence of the three epidemic equations: the
infection and recovery terms cancel and so do the two vaccination terms, so the time derivative
of the total density is accounted for by the three divergences and the diffusion alone.

The source's terminal costs `Eᵢ`, crowding and vaccine penalties `G_P, G_V` and production
penalty `G₀` are convex lower-semicontinuous functionals that it leaves to the application, with
quadratic choices in its experiments; they are carried here as fields of `Model`, so the cost
has exactly the shape of (2.8) without committing to those choices.

Source: Wonjun Lee, Siting Liu, Wuchen Li and Stanley Osher, *Mean field control problems for
vaccine distribution*, [arXiv:2104.11887v3](https://arxiv.org/abs/2104.11887v3) (July 2022),
§2.2 for the system (2.3), §2.3 for the kinetic cost (2.5) and the cost functional (2.8), §2.4
for the production constraints (2.9) and (2.10), and §2.5 for the minimisation problem
(2.11). Published as Research in the Mathematical Sciences 9 (2022) 51; its numbering and
text were not checked.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Epidemiology.MeanFieldVaccineControl

open MeasureTheory Set
open Domains.Biology.CancerGenomics.NonlocalChemotherapy (Space divergence)

open scoped ENNReal

variable {d : ℕ}

/-- **Classical Laplacian.** `Δρ(x)` is the sum over the coordinate directions of the second
directional derivatives of `ρ` at `x`, and `0` in a direction where the first derivative is not
differentiable. -/
noncomputable def laplacian (ρ : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-- **The data of the mean-field vaccine distribution problem.** The domain with its outward
normal, the horizon `T`, the end `T'` of vaccine production with `0 < T' < T`, the epidemic
rates, the vaccine efficiency `θ₁` and utilisation rate `θ₂`, the diffusion coefficients, the
symmetric infection kernel, the initial densities, the transport weights of the four
compartments, the terminal costs, the running penalties and the positive weight of the
quadratic regularisation. -/
structure Model (d : ℕ) where
  /-- The spatial domain. -/
  Ω : Set (Space d)
  /-- A defining function for the domain: `Ω` is where it is negative. -/
  φ : Space d → ℝ
  /-- The domain is the open sublevel set of the defining function. -/
  Ω_eq : Ω = {x | φ x < 0}
  /-- The defining function is continuously differentiable. -/
  φ_smooth : ContDiff ℝ 1 φ
  /-- Its gradient does not vanish on the boundary, so the boundary is a `C¹` hypersurface. -/
  φ_grad_ne : ∀ x ∈ frontier Ω, gradient φ x ≠ 0
  /-- The outward unit normal on the boundary, the normalised gradient of the defining
  function, through which the Neumann conditions are stated. -/
  normal : Space d → Space d
  /-- The normal is that normalised gradient on the boundary. -/
  normal_eq : ∀ x ∈ frontier Ω, normal x = ‖gradient φ x‖⁻¹ • gradient φ x
  /-- The horizon. -/
  T : ℝ
  /-- The time at which vaccine production stops and delivery begins. -/
  T' : ℝ
  /-- Production stops strictly inside the horizon. -/
  T'_pos : 0 < T'
  /-- Production stops strictly before the horizon. -/
  T'_lt_T : T' < T
  /-- The infection rate. -/
  β : ℝ
  /-- The recovery rate. -/
  γ : ℝ
  /-- The vaccine efficiency, the rate at which vaccine meeting a susceptible immunises. -/
  θ₁ : ℝ
  /-- The vaccine utilisation rate, the rate at which vaccine meeting a susceptible is used. -/
  θ₂ : ℝ
  /-- The diffusion coefficient of the susceptible compartment. -/
  ηS : ℝ
  /-- The diffusion coefficient of the infected compartment. -/
  ηI : ℝ
  /-- The diffusion coefficient of the recovered compartment. -/
  ηR : ℝ
  /-- The domain is bounded, as the source takes it. -/
  Ω_bounded : Bornology.IsBounded Ω
  /-- The infection kernel. -/
  K : Space d → Space d → ℝ
  /-- The kernel is symmetric, as the source takes it. -/
  K_symm : ∀ x y, K x y = K y x
  /-- The kernel is continuous. On the bounded domain this makes the infection field `conv` a
  genuine integral for densities that are continuous on the whole space, as in `IsSIRVSolution`.
  For other densities the product may fail to be integrable, and `conv` is then zero by
  convention. The source takes a Gaussian kernel. -/
  K_continuous : Continuous fun p : Space d × Space d => K p.1 p.2
  /-- The initial susceptible density. -/
  ρS₀ : Space d → ℝ
  /-- The initial infected density. -/
  ρI₀ : Space d → ℝ
  /-- The initial recovered density. -/
  ρR₀ : Space d → ℝ
  /-- The initial vaccine density. -/
  ρV₀ : Space d → ℝ
  /-- The transport weights `α_S, α_I, α_R, α_V` of the kinetic costs. -/
  α : Fin 4 → ℝ
  /-- Each transport weight is positive, as the source takes them; at a negative weight the
  kinetic cost would read as zero for positive density. -/
  α_pos : ∀ i, 0 < α i
  /-- The terminal costs of the four compartments, taken at the final densities. They take
  values in `ℝ≥0∞`, so that the indicator penalties of (2.10) are expressible. The source's
terminal costs and penalties are integrals over `Ω` of a function of the density; each field
here takes the whole density on `Space d`, and a model is expected to supply a functional that
depends only on its restriction to `Ω`. -/
  terminal : Fin 4 → (Space d → ℝ) → ℝ≥0∞
  /-- The running penalty on crowding, taken at the total population density. -/
  crowding : (Space d → ℝ) → ℝ≥0∞
  /-- The running penalty on vaccine concentration, which may be an indicator of (2.10). -/
  vaccinePenalty : (Space d → ℝ) → ℝ≥0∞
  /-- The running penalty on the production rate, which may be an indicator of (2.10). -/
  productionPenalty : (Space d → ℝ) → ℝ≥0∞
  /-- The weight of the quadratic regularisation. In the source, where every other term of the
  cost is convex, this term is what makes the cost strongly convex; that is not proved here. -/
  lam : ℝ
  /-- That weight is positive, which is what the strong convexity needs. -/
  lam_pos : 0 < lam

/-- **A control.** The four momentum fields and the vaccine production rate. -/
structure Control (d : ℕ) where
  /-- The momentum of the susceptible compartment. -/
  mS : ℝ → Space d → Space d
  /-- The momentum of the infected compartment. -/
  mI : ℝ → Space d → Space d
  /-- The momentum of the recovered compartment. -/
  mR : ℝ → Space d → Space d
  /-- The momentum of the vaccine compartment, used from `T'` on. -/
  mV : ℝ → Space d → Space d
  /-- The vaccine production rate. -/
  f : ℝ → Space d → ℝ

namespace Model

variable (M : Model d)

/-- **The nonlocal infection field.** `(K * ρ)(x) = ∫_Ω K(x, y) ρ(y) dy`, through which an
individual at `x` is exposed to the density `ρ` across the domain. This is a genuine integral when
the product is integrable, for example for `ρ` continuous on the whole space; otherwise the value
is zero by convention, as for the kernel `1` and the density `1 / y` on `(0, 1)`. -/
noncomputable def conv (ρ : Space d → ℝ) (x : Space d) : ℝ := ∫ y in M.Ω, M.K x y * ρ y

/-- **An admissible control.** The production rate is nonnegative while vaccines are produced,
the nonnegativity that the codomain of `f` in §2.2 and the constraints (2.9) impose. -/
def AdmissibleControl (c : Control d) : Prop :=
  ∀ t ∈ Ioo 0 M.T', ∀ x ∈ M.Ω, 0 ≤ c.f t x

/-- **A classical solution of the SIRV system (2.3).** The densities are twice continuously
differentiable in space, the three epidemic equations hold on `(0, T) × Ω`, vaccines are produced
and consumed on `(0, T') × Ω` and delivered on `(T', T) × Ω`, with a density that is continuous at
the switch `T'` and differentiable in time on the two open phases, no flux crosses the boundary,
and the initial densities are the model's.

This is a relaxation of the model: the densities are not required to be nonnegative, so negative
constants are allowed here; `kinetic` charges an infinite cost at a negative density. -/
structure IsSIRVSolution (ρS ρI ρR ρV : ℝ → Space d → ℝ) (c : Control d) : Prop where
  /-- Each density is continuous in time on the closed horizon, at each point of the domain:
  the trajectory runs from its initial data to its terminal value without jumps, so the values
  at `0` and at `T` are the limits of the values inside. -/
  continuous_in_time : ∀ x ∈ M.Ω,
    ContinuousOn (fun s => ρS s x) (Icc 0 M.T) ∧ ContinuousOn (fun s => ρI s x) (Icc 0 M.T) ∧
      ContinuousOn (fun s => ρR s x) (Icc 0 M.T) ∧ ContinuousOn (fun s => ρV s x) (Icc 0 M.T)
  /-- Each density is twice continuously differentiable in space at each time. -/
  smooth : ∀ t, ContDiff ℝ 2 (ρS t) ∧ ContDiff ℝ 2 (ρI t) ∧ ContDiff ℝ 2 (ρR t) ∧
    ContDiff ℝ 2 (ρV t)
  /-- Each momentum field is continuously differentiable in space at each time. -/
  smooth_momentum : ∀ t, ContDiff ℝ 1 (c.mS t) ∧ ContDiff ℝ 1 (c.mI t) ∧
    ContDiff ℝ 1 (c.mR t) ∧ ContDiff ℝ 1 (c.mV t)
  /-- The susceptible equation: transport, infection, diffusion and vaccination. -/
  susceptible : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ M.Ω,
    HasDerivAt (fun s => ρS s x)
      (-M.β * ρS t x * M.conv (ρI t) x + M.ηS ^ 2 / 2 * laplacian (ρS t) x
        - M.θ₁ * ρV t x * ρS t x - divergence (c.mS t) x) t
  /-- The infected equation: transport, infection, recovery and diffusion. -/
  infected : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ M.Ω,
    HasDerivAt (fun s => ρI s x)
      (M.β * ρS t x * M.conv (ρI t) x - M.γ * ρI t x + M.ηI ^ 2 / 2 * laplacian (ρI t) x
        - divergence (c.mI t) x) t
  /-- The recovered equation: transport, recovery, diffusion and vaccination. -/
  recovered : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ M.Ω,
    HasDerivAt (fun s => ρR s x)
      (M.γ * ρI t x + M.ηR ^ 2 / 2 * laplacian (ρR t) x + M.θ₁ * ρV t x * ρS t x
        - divergence (c.mR t) x) t
  /-- Vaccines are produced at the rate `f` and consumed, without moving, until `T'`. -/
  production : ∀ t ∈ Ioo 0 M.T', ∀ x ∈ M.Ω,
    HasDerivAt (fun s => ρV s x) (c.f t x - M.θ₂ * ρV t x * ρS t x) t
  /-- After `T'`, vaccines are delivered with their own momentum and consumed. The interval is
  open at `T'`: the production and delivery laws differ there, so a solution may have a corner
  at the switch, and continuity in time already ties the two phases together. -/
  delivery : ∀ t ∈ Ioo M.T' M.T, ∀ x ∈ M.Ω,
    HasDerivAt (fun s => ρV s x) (-M.θ₂ * ρV t x * ρS t x - divergence (c.mV t) x) t
  /-- No population or vaccine crosses the boundary: no momentum has a normal component there,
  and the three diffusing densities have no normal derivative. The vaccine density does not
  diffuse in (2.3), so no condition is imposed on its normal derivative. -/
  neumann : ∀ t ∈ Ioo 0 M.T, ∀ x ∈ frontier M.Ω,
    inner ℝ (c.mS t x) (M.normal x) = 0 ∧ inner ℝ (c.mI t x) (M.normal x) = 0 ∧
      inner ℝ (c.mR t x) (M.normal x) = 0 ∧ inner ℝ (c.mV t x) (M.normal x) = 0 ∧
      fderiv ℝ (ρS t) x (M.normal x) = 0 ∧ fderiv ℝ (ρI t) x (M.normal x) = 0 ∧
      fderiv ℝ (ρR t) x (M.normal x) = 0
  /-- The densities start from the model's initial data. -/
  initial : ∀ x ∈ M.Ω, ρS 0 x = M.ρS₀ x ∧ ρI 0 x = M.ρI₀ x ∧ ρR 0 x = M.ρR₀ x ∧
    ρV 0 x = M.ρV₀ x

/-- **The three epidemic equations conserve the population pointwise.** Summing them, the
infection and recovery terms cancel and so do the two vaccination terms, so the time derivative
of the total density is accounted for entirely by the divergences of the three momenta and the
diffusion. This is the pointwise form of the source's remark that the total population is
conserved; the integrated form needs the boundary condition as well. -/
theorem conserves_population {ρS ρI ρR ρV : ℝ → Space d → ℝ} {c : Control d}
    (h : M.IsSIRVSolution ρS ρI ρR ρV c) {t : ℝ} (ht : t ∈ Ioo 0 M.T)
    {x : Space d} (hx : x ∈ M.Ω) :
    HasDerivAt (fun s => ρS s x + ρI s x + ρR s x)
      (-(divergence (c.mS t) x + divergence (c.mI t) x + divergence (c.mR t) x)
        + (M.ηS ^ 2 / 2 * laplacian (ρS t) x + M.ηI ^ 2 / 2 * laplacian (ρI t) x
          + M.ηR ^ 2 / 2 * laplacian (ρR t) x)) t := by
  have hS := h.susceptible t ht x hx
  have hI := h.infected t ht x hx
  have hR := h.recovered t ht x hx
  have := (hS.add hI).add hR
  convert this using 1
  ring

/-- **The transport cost of one compartment at one time.** The integral over the domain of the
kinetic cost of its density and momentum, with the compartment's weight. -/
noncomputable def transportCost (a : ℝ) (ρ : Space d → ℝ) (m : Space d → Space d) : ℝ≥0∞ :=
  ∫⁻ x in M.Ω, kinetic a (ρ x) (m x)

/-- **The planner's cost (2.8).** The terminal costs of the four compartments, the transport
costs of the three epidemic compartments over `[0, T]` and of the vaccines over `[T', T]`, the
running penalties on crowding and on vaccine concentration over `[0, T]`, the penalty on
production over `[0, T']`, and the quadratic regularisation of the production rate and of every
density and momentum, whose weight is `lam`. The recovered term `terminal 2` is a functional of
`ρ_R(T)` that can encode the missing-recoveries penalty; it is not imposed here. In the source,
where the other terms are convex, the quadratic regularisation is what makes the cost strongly
convex; that is not proved here. -/
noncomputable def cost (ρS ρI ρR ρV : ℝ → Space d → ℝ) (c : Control d) : ℝ≥0∞ :=
  (M.terminal 0 (ρS M.T) + M.terminal 1 (ρI M.T) + M.terminal 2 (ρR M.T)
      + M.terminal 3 (ρV M.T))
    + (∫⁻ t in Ioo 0 M.T, (M.transportCost (M.α 0) (ρS t) (c.mS t)
        + M.transportCost (M.α 1) (ρI t) (c.mI t) + M.transportCost (M.α 2) (ρR t) (c.mR t)))
    + (∫⁻ t in Ioo M.T' M.T, M.transportCost (M.α 3) (ρV t) (c.mV t))
    + (∫⁻ t in Ioo 0 M.T,
        (M.crowding (fun x => ρS t x + ρI t x + ρR t x) + M.vaccinePenalty (ρV t)))
    + (∫⁻ t in Ioo 0 M.T', M.productionPenalty (c.f t))
    + (∫⁻ t in Ioo 0 M.T, ∫⁻ x in M.Ω, ENNReal.ofReal (M.lam / 2 *
        (c.f t x ^ 2 + (ρS t x ^ 2 + ‖c.mS t x‖ ^ 2) + (ρI t x ^ 2 + ‖c.mI t x‖ ^ 2)
          + (ρR t x ^ 2 + ‖c.mR t x‖ ^ 2) + (ρV t x ^ 2 + ‖c.mV t x‖ ^ 2))))

/-- **The mean-field control problem.** An admissible control, together with a state solving the
SIRV system, is optimal when no other admissible control with a solving state costs less: the
source's minimisation problem (2.11) of §2.5, minimising the cost (2.8) subject to the system (2.3),
in a relaxed form: production is nonnegative, and the other constraints of (2.9) count only as far
as the supplied penalties express them. With zero penalties no capacity or factory condition is
enforced. -/
def IsOptimalControl (ρS ρI ρR ρV : ℝ → Space d → ℝ) (c : Control d) : Prop :=
  M.AdmissibleControl c ∧ M.IsSIRVSolution ρS ρI ρR ρV c ∧
    ∀ (σS σI σR σV : ℝ → Space d → ℝ) (e : Control d),
      M.AdmissibleControl e → M.IsSIRVSolution σS σI σR σV e →
        M.cost ρS ρI ρR ρV c ≤ M.cost σS σI σR σV e

end Model

end Domains.Biology.Epidemiology.MeanFieldVaccineControl
