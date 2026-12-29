/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Free energy of solute diffusion and osmotic membrane flow

Two smooth extensions represent the intracellular (`0`) and extracellular (`1`) traces.
Spatial derivatives are derivatives of these extensions; no continuity of concentrations
or pressure across the membrane is imposed.
-/

@[expose] public section

namespace WantedExt.Biology.MembraneFreeEnergyWanted

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- Three-dimensional Euclidean physical space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Intracellular trace minus extracellular trace, using the same outward normal. -/
def jump {V : Type*} [Sub V] (f : Fin 2 → V) : V := f 0 - f 1

/-- Divergence in the standard orthonormal coordinates of physical space. -/
noncomputable def spatialDivergence (v : Space → Space) (x : Space) : ℝ :=
  ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j

/-- Squared Frobenius norm of a velocity gradient, as the sum of squared column norms. -/
noncomputable def velocityGradientSq (v : Space → Space) (x : Space) : ℝ :=
  ∑ j : Fin 3, ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ 2

/-- Level sets and a material parametrization of the moving membrane. -/
structure Geometry where
  outerLevel : Space → ℝ
  membraneLevel : ℝ → Space → ℝ
  position : ℝ → Space ≃ₜ Space
  referenceTime : ℝ

/-- The fixed outer domain: the points where the outer level function is negative,
`{x | g.outerLevel x < 0}`. -/
def Geometry.domain (g : Geometry) : Set Space := {x | g.outerLevel x < 0}

/-- The two fluid regions at time `t`, inside the outer domain: the intracellular region (index
`0`), `g.domain ∩ {x | g.membraneLevel t x < 0}`, and the extracellular region (index `1`),
`g.domain ∩ {x | 0 < g.membraneLevel t x}`. -/
def Geometry.region (g : Geometry) (s : Fin 2) (t : ℝ) : Set Space :=
  g.domain ∩ {x | if s = 0 then g.membraneLevel t x < 0 else 0 < g.membraneLevel t x}

/-- The membrane is the zero level set. -/
def Geometry.membrane (g : Geometry) (t : ℝ) : Set Space :=
  {x | g.membraneLevel t x = 0}

/-- The normal points from the negative intracellular level set to the extracellular region. -/
noncomputable def Geometry.normal (g : Geometry) (t : ℝ) (x : Space) : Space :=
  ‖gradient (g.membraneLevel t) x‖⁻¹ • gradient (g.membraneLevel t) x

/-- Outward normal to the fixed domain. -/
noncomputable def Geometry.outerNormal (g : Geometry) (x : Space) : Space :=
  ‖gradient g.outerLevel x‖⁻¹ • gradient g.outerLevel x

/-- Material membrane velocity at its current spatial position. -/
noncomputable def Geometry.membraneVelocity (g : Geometry) (t : ℝ) (x : Space) : Space :=
  deriv (fun r => g.position r ((g.position t).symm x)) t

/-- Surface area, normalized to agree with Euclidean two-dimensional Lebesgue measure. -/
noncomputable def Geometry.surfaceMeasure (g : Geometry) (t : ℝ) : Measure Space :=
  (Measure.euclideanHausdorffMeasure 2).restrict (g.membrane t)

/-- A membrane configuration maps reference membrane points to their current positions. -/
def Geometry.configuration (g : Geometry) (t : ℝ) :
    {x // x ∈ g.membrane g.referenceTime} → Space :=
  fun x => g.position t x.val

/-- Fields for finitely many uncharged solutes and an elastic membrane energy functional. -/
structure Model (g : Geometry) (N : ℕ) where
  entropy : (Fin N → ℝ) → ℝ
  concentrationDomain : Set (Fin N → ℝ)
  concentration : Fin 2 → ℝ → Space → Fin N → ℝ
  velocity : Fin 2 → ℝ → Space → Space
  pressure : Fin 2 → ℝ → Space → ℝ
  diffusion : Fin 2 → Fin N → ℝ
  viscosity : ℝ
  thermalEnergy : ℝ
  passiveSoluteFlux : ℝ → Space → Fin N → ℝ
  activeSoluteFlux : ℝ → Space → Fin N → ℝ
  waterFlux : ℝ → Space → ℝ
  elasticForce : ℝ → Space → Space
  elasticEnergy : ({x // x ∈ g.membrane g.referenceTime} → Space) → ℝ

/-- Chemical potential is the partial derivative of the general entropy density. -/
noncomputable def Model.chemicalPotential {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin N) : ℝ :=
  fderiv ℝ m.entropy (m.concentration s t x) (Pi.single k 1)

/-- The entropic water potential `σ(c) - ∑ₖ cₖ μₖ`, where `σ = m.entropy` is the entropy density,
`c = m.concentration s t x` the side-`s` concentrations at `(t, x)` and
`μₖ = m.chemicalPotential s t x k` the chemical potentials. -/
noncomputable def Model.entropicWaterPotential {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : ℝ :=
  m.entropy (m.concentration s t x) -
    ∑ k, m.concentration s t x k * m.chemicalPotential s t x k

/-- The Newtonian stress `η (∇u + (∇u)ᵀ) - p I` on side `s` at `(t, x)`, with `η = m.viscosity`,
`u = m.velocity s t` and `p = m.pressure s t x`; `(∇u)ᵀ` is the Euclidean adjoint of the velocity
gradient. -/
noncomputable def Model.stress {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  m.viscosity • (fderiv ℝ (m.velocity s t) x + (fderiv ℝ (m.velocity s t) x).adjoint) -
    m.pressure s t x • ContinuousLinearMap.id ℝ Space

/-- The water potential on side `s` at `(t, x)`: the entropic water potential minus the normal
stress, `m.entropicWaterPotential s t x - n · (Σ n)`, with `n = g.normal t x` and
`Σ = m.stress s t x`. -/
noncomputable def Model.waterPotential {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : ℝ :=
  m.entropicWaterPotential s t x -
    inner ℝ (g.normal t x) (m.stress s t x (g.normal t x))

/-- The total flux of solute `k` on side `s` at `(t, x)` in the stationary frame:
`cₖ u - (cₖ Dₖ / (k_B T)) ∇μₖ`, with `cₖ = m.concentration s t x k`, `u = m.velocity s t x`,
`Dₖ = m.diffusion s k`, `k_B T = m.thermalEnergy` and `μₖ = m.chemicalPotential s t · k`. -/
noncomputable def Model.soluteFlux {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin N) : Space :=
  m.concentration s t x k • m.velocity s t x -
    (m.concentration s t x k * m.diffusion s k / m.thermalEnergy) •
      gradient (fun y => m.chemicalPotential s t y k) x

/-- The bulk dissipation density on side `s` at `(t, x)`: `η ‖∇u‖² + ∑ₖ (cₖ Dₖ / (k_B T)) ‖∇μₖ‖²`,
where `‖∇u‖²` is the squared Frobenius norm of the velocity gradient (`velocityGradientSq`),
`η = m.viscosity`, and `cₖ`, `Dₖ`, `k_B T` and `μₖ` are as in the solute flux. -/
noncomputable def Model.bulkDissipationDensity {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : ℝ :=
  m.viscosity * velocityGradientSq (m.velocity s t) x +
    ∑ k, (m.concentration s t x k * m.diffusion s k / m.thermalEnergy) *
      ‖gradient (fun y => m.chemicalPotential s t y k) x‖ ^ 2

/-- The passive membrane dissipation density at `(t, x)`: `[ψ] j_w + ∑ₖ [μₖ] jₖ`, where `[·]` is the
jump (intracellular minus extracellular) of the water potential `ψ` and of the chemical potentials
`μₖ`, `j_w = m.waterFlux t x` and `jₖ = m.passiveSoluteFlux t x k`. -/
noncomputable def Model.passiveDissipationDensity {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) (x : Space) : ℝ :=
  jump (fun s => m.waterPotential s t x) * m.waterFlux t x +
    ∑ k, jump (fun s => m.chemicalPotential s t x k) * m.passiveSoluteFlux t x k

/-- The active power density at `(t, x)`: `∑ₖ [μₖ] aₖ`, the jumps (intracellular minus
extracellular) of the chemical potentials times the active solute fluxes
`aₖ = m.activeSoluteFlux t x k`; no sign is imposed on it. -/
noncomputable def Model.activePowerDensity {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) (x : Space) : ℝ :=
  ∑ k, jump (fun s => m.chemicalPotential s t x k) * m.activeSoluteFlux t x k

/-- The solute free energy at time `t`: `∑ₛ ∫_{g.region s t} σ(cₛ(t, x)) dx`, the entropy density
`σ = m.entropy` of the side-`s` concentrations integrated separately over the two fluid regions. -/
noncomputable def Model.soluteFreeEnergy {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∑ s : Fin 2, ∫ x in g.region s t, m.entropy (m.concentration s t x)

/-- Total free energy of the solutes and the current elastic configuration. -/
noncomputable def Model.totalFreeEnergy {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  m.soluteFreeEnergy t + m.elasticEnergy (g.configuration t)

/-- The bulk passive dissipation `I_p` at time `t`:
`∑ₛ ∫_{g.region s t} m.bulkDissipationDensity s t x dx`, the bulk dissipation density integrated
over the two fluid regions. -/
noncomputable def Model.bulkDissipation {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∑ s : Fin 2, ∫ x in g.region s t, m.bulkDissipationDensity s t x

/-- The membrane passive dissipation `J_p` at time `t`: the passive dissipation density
`m.passiveDissipationDensity t` integrated over the membrane against the surface measure
`g.surfaceMeasure t`. -/
noncomputable def Model.passiveDissipation {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∫ x, m.passiveDissipationDensity t x ∂g.surfaceMeasure t

/-- The signed membrane pump power `J_a` at time `t`: the active power density
`m.activePowerDensity t` integrated over the membrane against the surface measure
`g.surfaceMeasure t`. -/
noncomputable def Model.activePower {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∫ x, m.activePowerDensity t x ∂g.surfaceMeasure t

/-- Smooth bounded geometry on the closed time interval `[a, b]`, which contains the reference
time. The outer domain is nonempty with compact closure, and its level function is smooth, with
nonzero gradient on the boundary. As functions of time and space, the membrane level function, the
material parametrization and its inverse are smooth at every time in `[a, b]` and every point of
space. The parametrization is the identity at the reference time and maps both regions and the
membrane at that time onto those at each time in `[a, b]`. At each such time the membrane is
compact, nonempty and of finite area, and the gradient of its level function does not vanish on it;
the closure of the intracellular region lies in the outer domain, the boundary of that region is
the membrane, and the boundary of the extracellular region is the membrane together with the
boundary of the outer domain. -/
structure SmoothGeometry (g : Geometry) (a b : ℝ) : Prop where
  referenceTime_mem : g.referenceTime ∈ Icc a b
  domain_nonempty : g.domain.Nonempty
  bounded : IsCompact (closure g.domain)
  outer_smooth : ContDiff ℝ ∞ g.outerLevel
  outer_regular : ∀ x ∈ frontier g.domain, gradient g.outerLevel x ≠ 0
  level_smooth : ∀ t ∈ Icc a b, ∀ x : Space,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => g.membraneLevel z.1 z.2) (t, x)
  position_smooth : ∀ t ∈ Icc a b, ∀ x : Space,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => g.position z.1 z.2) (t, x)
  inverse_smooth : ∀ t ∈ Icc a b, ∀ x : Space,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => (g.position z.1).symm z.2) (t, x)
  reference_position : g.position g.referenceTime = Homeomorph.refl Space
  transport_regions : ∀ t ∈ Icc a b, ∀ s : Fin 2,
    g.position t '' g.region s g.referenceTime = g.region s t
  transport_membrane : ∀ t ∈ Icc a b,
    g.position t '' g.membrane g.referenceTime = g.membrane t
  membrane_compact : ∀ t ∈ Icc a b, IsCompact (g.membrane t)
  membrane_nonempty : ∀ t ∈ Icc a b, (g.membrane t).Nonempty
  membrane_regular : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    gradient (g.membraneLevel t) x ≠ 0
  interior_containment : ∀ t ∈ Icc a b, closure (g.region 0 t) ⊆ g.domain
  interior_boundary : ∀ t ∈ Icc a b, frontier (g.region 0 t) = g.membrane t
  exterior_boundary : ∀ t ∈ Icc a b,
    frontier (g.region 1 t) = g.membrane t ∪ frontier g.domain
  surface_finite : ∀ t ∈ Icc a b, g.surfaceMeasure t univ < ⊤

/-- Smooth admissible fields on `[a, b]`. The entropy density is smooth on the open concentration
domain, the thermal energy and the viscosity are positive, and the diffusion coefficients are
nonnegative. At every time in `[a, b]`, the concentrations on the closure of each region are
nonnegative and lie in the concentration domain; concentrations, velocity and pressure are smooth
in time and space at every point of that closure, so that each side has a smooth extension across
the membrane; the passive and active solute fluxes, the water flux and the elastic force are smooth
in time and space at every point of the membrane; the entropy density and the bulk dissipation
density are integrable over each region; and the passive dissipation density, the active power
density and the power density of the elastic force are integrable over the membrane. The total free
energy is continuous on `[a, b]`. These conditions make explicit the smooth-solution regularity in
the source.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic
Water Flow and its Energetic Structure" (2011), Section 2.1 and Theorem 2.1,
https://doi.org/10.48550/arXiv.1101.5193. -/
structure SmoothFields {g : Geometry} {N : ℕ} (m : Model g N) (a b : ℝ) : Prop where
  concentrationDomain_open : IsOpen m.concentrationDomain
  entropy_smooth : ContDiffOn ℝ ∞ m.entropy m.concentrationDomain
  thermalEnergy_pos : 0 < m.thermalEnergy
  viscosity_pos : 0 < m.viscosity
  diffusion_nonneg : ∀ s k, 0 ≤ m.diffusion s k
  concentration_admissible : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    m.concentration s t x ∈ m.concentrationDomain ∧ ∀ k, 0 ≤ m.concentration s t x k
  concentration_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.concentration s z.1 z.2) (t, x)
  velocity_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.velocity s z.1 z.2) (t, x)
  pressure_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.pressure s z.1 z.2) (t, x)
  passiveFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.passiveSoluteFlux z.1 z.2) (t, x)
  activeFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.activeSoluteFlux z.1 z.2) (t, x)
  waterFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.waterFlux z.1 z.2) (t, x)
  elasticForce_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.elasticForce z.1 z.2) (t, x)
  entropy_integrable : ∀ s t, t ∈ Icc a b →
    IntegrableOn (fun x => m.entropy (m.concentration s t x)) (g.region s t)
  bulk_integrable : ∀ s t, t ∈ Icc a b →
    IntegrableOn (m.bulkDissipationDensity s t) (g.region s t)
  passive_integrable : ∀ t ∈ Icc a b,
    Integrable (m.passiveDissipationDensity t) (g.surfaceMeasure t)
  active_integrable : ∀ t ∈ Icc a b,
    Integrable (m.activePowerDensity t) (g.surfaceMeasure t)
  elasticPower_integrable : ∀ t ∈ Icc a b,
    Integrable (fun x => inner ℝ (m.elasticForce t x) (g.membraneVelocity t x))
      (g.surfaceMeasure t)
  energy_continuous : ContinuousOn m.totalFreeEnergy (Icc a b)

/-- For `t` in `(a, b)`: in each fluid region, advection–diffusion
`∂ₜcₖ + ∇·(cₖ u) = ∇·((cₖ Dₖ / (k_B T)) ∇μₖ)`, Stokes flow `η Δu - ∇p = 0` and incompressibility
`∇·u = 0`; on the membrane, on both faces, solute conservation `Jₖ·n = cₖ (w·n) + jₖ + aₖ` and
osmotic slip `u - w = j_w n`, with `w` the membrane velocity and `n` the normal pointing out of the
intracellular region, force balance `[Σ n] = F` and the elastic variation
`d/dt E(configuration) = -∫ F·w dS`; on the outer wall, no extracellular solute flux `Jₖ·ν = 0` and
no slip `u = 0`. For `t` in `[a, b]`, the passivity inequalities `[μₖ] jₖ ≥ 0` and `[ψ] j_w ≥ 0`
hold on the membrane. -/
structure MembraneEquations {g : Geometry} {N : ℕ} (m : Model g N) (a b : ℝ) : Prop where
  advection_diffusion : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t → ∀ k,
    deriv (fun r => m.concentration s r x k) t +
        spatialDivergence (fun y => m.concentration s t y k • m.velocity s t y) x =
      spatialDivergence (fun y =>
        (m.concentration s t y k * m.diffusion s k / m.thermalEnergy) •
          gradient (fun z => m.chemicalPotential s t z k) y) x
  stokes : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    m.viscosity • Laplacian.laplacian (m.velocity s t) x -
      gradient (m.pressure s t) x = 0
  incompressible : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    spatialDivergence (m.velocity s t) x = 0
  solute_conservation : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s k,
    inner ℝ (m.soluteFlux s t x k) (g.normal t x) =
      m.concentration s t x k * inner ℝ (g.membraneVelocity t x) (g.normal t x) +
        m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k
  solute_passive : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, ∀ k,
    0 ≤ jump (fun s => m.chemicalPotential s t x k) * m.passiveSoluteFlux t x k
  force_balance : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t,
    jump (fun s => m.stress s t x (g.normal t x)) = m.elasticForce t x
  elastic_variation : ∀ t ∈ Ioo a b,
    HasDerivAt (fun r => m.elasticEnergy (g.configuration r))
      (-(∫ x, inner ℝ (m.elasticForce t x) (g.membraneVelocity t x)
        ∂g.surfaceMeasure t)) t
  osmotic_slip : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s,
    m.velocity s t x - g.membraneVelocity t x = m.waterFlux t x • g.normal t x
  water_passive : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    0 ≤ jump (fun s => m.waterPotential s t x) * m.waterFlux t x
  outer_solute_noFlux : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain, ∀ k,
    inner ℝ (m.soluteFlux 1 t x k) (g.outerNormal x) = 0
  outer_noSlip : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain, m.velocity 1 t x = 0

/-- Free-energy identity for finitely many uncharged solutes in an incompressible Stokes
fluid separated by a smooth moving elastic membrane. For general smooth entropy `ω`,
`μₖ = ∂ω/∂cₖ` and `π_w = ω - ∑ cₖ μₖ`; the dilute entropy
`∑ k, k_B T cₖ log cₖ` is included wherever the concentrations are positive.

The total energy satisfies `d(G_S + E_elas)/dt = -I_p - J_p - J_a` at every interior
time. Both passive dissipations are nonnegative. If every membrane pump flux vanishes,
energy is nonincreasing on the entire closed time interval, including its endpoints.

The source's smooth-solution assumptions are expressed by regular level sets, a smooth
material parametrization, smooth one-sided field extensions, an open entropy domain,
nonnegative concentrations and diffusion coefficients, positive viscosity and thermal
energy, integrable densities, and continuity of the total energy on `[a, b]`.
The energy functional depends on the membrane configuration; its prescribed elastic
variation is a hypothesis, while the total-energy identity is a conclusion.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic
Water Flow and its Energetic Structure" (2011), Section 2, Theorem 2.1,
https://doi.org/10.48550/arXiv.1101.5193. The source takes one diffusion coefficient
per solute and a hyperelastic membrane; the source does not prove the identity for
diffusion coefficients that differ between the two regions or for an elastic energy
given only through its power identity. -/
theorem_wanted membrane_free_energy_identity (g : Geometry) (N : ℕ) (m : Model g N)
    (a b : ℝ) (hab : a < b) (hgeometry : SmoothGeometry g a b)
    (hfields : SmoothFields m a b) (hequations : MembraneEquations m a b) :
    (∀ t ∈ Ioo a b,
      HasDerivAt m.totalFreeEnergy
        (-m.bulkDissipation t - m.passiveDissipation t - m.activePower t) t) ∧
    (∀ t ∈ Icc a b, 0 ≤ m.bulkDissipation t) ∧
    (∀ t ∈ Icc a b, 0 ≤ m.passiveDissipation t) ∧
    ((∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, ∀ k, m.activeSoluteFlux t x k = 0) →
      AntitoneOn m.totalFreeEnergy (Icc a b))

end WantedExt.Biology.MembraneFreeEnergyWanted
