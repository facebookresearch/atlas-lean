/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.MembraneFreeEnergyWanted

/-!
# Free energy of electrodiffusion with osmotic water flow and membrane capacitance

The charged extension of `WantedExt.Biology.MembraneFreeEnergyWanted`: ions of valence `zₖ` with
electrochemical potentials `μₖ = ∂ω/∂cₖ + q zₖ φ`, an electrostatic potential `φ` solving the
Poisson equation with a capacitor condition on the moving membrane, Stokes flow with the
electrostatic body force, and a membrane force balance with the Maxwell stress and the capacitive
force. The geometry, the uncharged fields and the entropic and mechanical parts of the model are
those of the uncharged framework; only the terms that contain the chemical potential change.

## References

Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and its
Energetic Structure" (2011), Section 3, Eqs. (3.1)–(3.12), Theorem 3.1 and Eq. (3.15),
https://doi.org/10.48550/arXiv.1101.5193.
-/

@[expose] public section

namespace WantedExt.Biology.ElectroOsmoticFreeEnergyWanted

open MeasureTheory Set
open WantedExt.Biology.MembraneFreeEnergyWanted
open scoped ContDiff

/-- The divergence `∇ · n` at `x` of the normalized gradient `n = ∇L / |∇L|` (`g.normal t`) of
the membrane level function `L = g.membraneLevel t`; `n` points from where `L < 0` (intracellular)
to where `L > 0` (extracellular).

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, after Eq. (3.10) and Eq. (3.18),
https://doi.org/10.48550/arXiv.1101.5193, for the sum `κ_Γ` of the principal curvatures of the
membrane, which this divergence stands for on the membrane; the source does not give the divergence
formula. -/
noncomputable def curvature (g : Geometry) (t : ℝ) (x : Space) : ℝ :=
  spatialDivergence (g.normal t) x

/-- The surface gradient `∇_Γ w = ∇w - n (n · ∇w)` at `x` of a function `w` defined near the
membrane, with `n = g.normal t x`.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, after Eq. (3.10),
https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def surfaceGradient (g : Geometry) (t : ℝ) (w : Space → ℝ) (x : Space) : Space :=
  gradient w x - inner ℝ (g.normal t x) (gradient w x) • g.normal t x

/-- The fields of the charged model: an uncharged model `toModel` (concentrations, velocity,
pressure, fluxes and elastic energy), together with the elementary charge `q = charge`, the
valences `zₖ = valence k`, the dielectric constant `ε = permittivity`, the one-sided extensions
`φ = potential` of the electrostatic potential (`0` intracellular, `1` extracellular), the membrane
capacitance per unit area `C_m = capacitance` as a function of the areal stretch, and the areal
stretch `Q = stretch` of the membrane relative to a fixed rest configuration, which the membrane
need not take on the time interval considered.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Eqs. (3.1)–(3.4),
https://doi.org/10.48550/arXiv.1101.5193. -/
structure ElectroModel (g : Geometry) (N : ℕ) extends Model g N where
  charge : ℝ
  valence : Fin N → ℝ
  permittivity : ℝ
  potential : Fin 2 → ℝ → Space → ℝ
  capacitance : ℝ → ℝ
  stretch : ℝ → Space → ℝ

variable {g : Geometry} {N : ℕ}

/-- The electrochemical potential `μₖ = σₖ + q zₖ φ` of ion `k` on side `s` at `(t, x)`, where
`σₖ = ∂ω/∂cₖ` is the entropic chemical potential `m.chemicalPotential s t x k` of the uncharged
model.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Eq. (3.1), https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.electrochemicalPotential (m : ElectroModel g N) (s : Fin 2)
    (t : ℝ) (x : Space) (k : Fin N) : ℝ :=
  m.chemicalPotential s t x k + m.charge * m.valence k * m.potential s t x

/-- The total flux of ion `k` on side `s` at `(t, x)`: `cₖ u - (cₖ Dₖ / (k_B T)) ∇μₖ`, with the
electrochemical potential `μₖ`, the concentration `cₖ`, the velocity `u`, the diffusion coefficient
`Dₖ` and the thermal energy `k_B T` of the model.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eqs. (2.4)–(2.5) with Eq. (3.1),
https://doi.org/10.48550/arXiv.1101.5193. The source takes one diffusion coefficient per ion; here
it may differ between the two sides. -/
noncomputable def ElectroModel.soluteFlux (m : ElectroModel g N) (s : Fin 2) (t : ℝ)
    (x : Space) (k : Fin N) : Space :=
  m.concentration s t x k • m.velocity s t x -
    (m.concentration s t x k * m.diffusion s k / m.thermalEnergy) •
      gradient (fun y => m.electrochemicalPotential s t y k) x

/-- The charge density `∑ₖ q zₖ cₖ` on side `s` at `(t, x)`.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Eqs. (3.2) and (3.7),
https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.chargeDensity (m : ElectroModel g N) (s : Fin 2) (t : ℝ)
    (x : Space) : ℝ :=
  ∑ k, m.charge * m.valence k * m.concentration s t x k

/-- The Maxwell stress `Σ_e(φ) = ε (∇φ ⊗ ∇φ - ½ |∇φ|² I)` on side `s` at `(t, x)`, as the linear
map `v ↦ ε ((∇φ · v) ∇φ - ½ |∇φ|² v)`, with `φ = m.potential s t`.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Eq. (3.8), https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.maxwellStress (m : ElectroModel g N) (s : Fin 2) (t : ℝ)
    (x : Space) : Space →L[ℝ] Space :=
  m.permittivity • ((innerSL ℝ (gradient (m.potential s t) x)).smulRight
      (gradient (m.potential s t) x) -
    ((1 / 2 : ℝ) * ‖gradient (m.potential s t) x‖ ^ 2) • ContinuousLinearMap.id ℝ Space)

/-- The capacitive tension `τ_cap = ½ (C_m(Q) + Q C_m'(Q)) [φ]²` at `(t, x)`, with the stretch
`Q = m.stretch t x`, the capacitance law `C_m = m.capacitance`, its derivative `C_m'`, and the jump
`[φ]` (intracellular minus extracellular) of the potential.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Eq. (3.10), https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.capacitiveTension (m : ElectroModel g N) (t : ℝ) (x : Space) : ℝ :=
  (1 / 2 : ℝ) * (m.capacitance (m.stretch t x) +
      m.stretch t x * deriv m.capacitance (m.stretch t x)) *
    jump (fun s => m.potential s t x) ^ 2

/-- The capacitive force `F_cap = τ_cap κ_Γ n - ∇_Γ τ_cap` at `(t, x)`, with the capacitive tension
`τ_cap`, the curvature `κ_Γ`, the normal `n` and the surface gradient `∇_Γ`.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Eq. (3.10), https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.capacitiveForce (m : ElectroModel g N) (t : ℝ) (x : Space) :
    Space :=
  (m.capacitiveTension t x * curvature g t x) • g.normal t x -
    surfaceGradient g t (m.capacitiveTension t) x

/-- The bulk dissipation density on side `s` at `(t, x)`: `η ‖∇u‖² + ∑ₖ (cₖ Dₖ / (k_B T)) ‖∇μₖ‖²`,
with the electrochemical potentials `μₖ` and the squared Frobenius norm `‖∇u‖²` of the velocity
gradient.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eq. (2.20) (`I_p`), with Eq. (3.1) as Theorem 3.1 directs,
https://doi.org/10.48550/arXiv.1101.5193. The source takes one diffusion coefficient per ion; here
it may differ between the two sides. -/
noncomputable def ElectroModel.bulkDissipationDensity (m : ElectroModel g N) (s : Fin 2) (t : ℝ)
    (x : Space) : ℝ :=
  m.viscosity * velocityGradientSq (m.velocity s t) x +
    ∑ k, (m.concentration s t x k * m.diffusion s k / m.thermalEnergy) *
      ‖gradient (fun y => m.electrochemicalPotential s t y k) x‖ ^ 2

/-- The bulk passive dissipation `I_p` at time `t`: the bulk dissipation density integrated over
the two fluid regions.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eq. (2.20), with Eq. (3.1) as Theorem 3.1 directs,
https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.bulkDissipation (m : ElectroModel g N) (t : ℝ) : ℝ :=
  ∑ s : Fin 2, ∫ x in g.region s t, m.bulkDissipationDensity s t x

/-- The passive membrane dissipation density at `(t, x)`: `[ψ] j_w + ∑ₖ [μₖ] jₖ`, with the water
potential `ψ` of the uncharged model, the electrochemical potentials `μₖ`, the water flux `j_w` and
the passive ion fluxes `jₖ`; `[·]` is the jump, intracellular minus extracellular.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eq. (2.20) (`J_p`), with Eq. (3.1) as Theorem 3.1 directs and the
water potential unchanged (Section 3.1), https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.passiveDissipationDensity (m : ElectroModel g N) (t : ℝ)
    (x : Space) : ℝ :=
  jump (fun s => m.waterPotential s t x) * m.waterFlux t x +
    ∑ k, jump (fun s => m.electrochemicalPotential s t x k) * m.passiveSoluteFlux t x k

/-- The membrane passive dissipation `J_p` at time `t`: the passive dissipation density integrated
over the membrane against its surface measure.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eq. (2.20), with Eq. (3.1) as Theorem 3.1 directs,
https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.passiveDissipation (m : ElectroModel g N) (t : ℝ) : ℝ :=
  ∫ x, m.passiveDissipationDensity t x ∂g.surfaceMeasure t

/-- The active power density at `(t, x)`: `∑ₖ [μₖ] aₖ`, the jumps of the electrochemical
potentials times the active ion fluxes `aₖ`; no sign is imposed on it.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eq. (2.20) (`J_a`), with Eq. (3.1) as Theorem 3.1 directs,
https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.activePowerDensity (m : ElectroModel g N) (t : ℝ) (x : Space) :
    ℝ :=
  ∑ k, jump (fun s => m.electrochemicalPotential s t x k) * m.activeSoluteFlux t x k

/-- The membrane pump power `J_a` at time `t`: the active power density integrated over the
membrane against its surface measure.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eq. (2.20), with Eq. (3.1) as Theorem 3.1 directs,
https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.activePower (m : ElectroModel g N) (t : ℝ) : ℝ :=
  ∫ x, m.activePowerDensity t x ∂g.surfaceMeasure t

/-- The electrostatic energy `E_elec` at time `t`:
`∑ₛ ∫_{g.region s t} ½ ε |∇φ|² dx + ∫_Γ ½ C_m(Q) [φ]² dm_Γ`, the field energy in the two fluid
regions plus the capacitor energy of the membrane.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Theorem 3.1, Eq. (3.15), where the bulk integral is printed over
`Ω_e ∪ Ω_e` for `Ω_i ∪ Ω_e`, https://doi.org/10.48550/arXiv.1101.5193. -/
noncomputable def ElectroModel.electricEnergy (m : ElectroModel g N) (t : ℝ) : ℝ :=
  (∑ s : Fin 2, ∫ x in g.region s t,
      (1 / 2 : ℝ) * m.permittivity * ‖gradient (m.potential s t) x‖ ^ 2) +
    ∫ x, (1 / 2 : ℝ) * m.capacitance (m.stretch t x) * jump (fun s => m.potential s t x) ^ 2
      ∂g.surfaceMeasure t

/-- The total free energy `G_S + E_elas + E_elec` at time `t`: the uncharged total free energy
(solute free energy plus elastic energy) plus the electrostatic energy.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Theorem 3.1, Eq. (3.15), https://doi.org/10.48550/arXiv.1101.5193.
-/
noncomputable def ElectroModel.totalFreeEnergy (m : ElectroModel g N) (t : ℝ) : ℝ :=
  m.toModel.totalFreeEnergy t + m.electricEnergy t

/-- Smooth admissible charged fields on `[a, b]`: the regularity of the uncharged framework's
`SmoothFields` for the shared fields, a smooth capacitance law on positive stretches, a positive
smooth stretch on the membrane, smooth one-sided extensions of the potential, finite integrals of
the charged dissipation, active power and energy densities, and continuity of the total free energy
on `[a, b]`. The stretch relates the surface measures at time `t` and at the reference time `t₀` of
the material parametrization by `dm_Γ(t) = (Q(t) / Q(t₀)) dm_Γ(t₀)`, transported by that
parametrization, so that `Q` is measured against a fixed rest configuration (`dm_Γ = Q dm_Γref`),
which the membrane need not take on `[a, b]`.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Theorem 3.1 ("smooth functions"), the sentence after Eq. (2.12)
and Eq. (3.4) for the stretch, https://doi.org/10.48550/arXiv.1101.5193. -/
structure ElectroSmoothFields (m : ElectroModel g N) (a b : ℝ) : Prop where
  concentrationDomain_open : IsOpen m.concentrationDomain
  entropy_smooth : ContDiffOn ℝ ∞ m.entropy m.concentrationDomain
  thermalEnergy_pos : 0 < m.thermalEnergy
  viscosity_pos : 0 < m.viscosity
  diffusion_nonneg : ∀ s k, 0 ≤ m.diffusion s k
  capacitance_smooth : ContDiffOn ℝ ∞ m.capacitance (Ioi 0)
  concentration_admissible : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    m.concentration s t x ∈ m.concentrationDomain ∧ ∀ k, 0 ≤ m.concentration s t x k
  concentration_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.concentration s z.1 z.2) (t, x)
  velocity_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.velocity s z.1 z.2) (t, x)
  pressure_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.pressure s z.1 z.2) (t, x)
  potential_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.potential s z.1 z.2) (t, x)
  passiveFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.passiveSoluteFlux z.1 z.2) (t, x)
  activeFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.activeSoluteFlux z.1 z.2) (t, x)
  waterFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.waterFlux z.1 z.2) (t, x)
  elasticForce_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.elasticForce z.1 z.2) (t, x)
  stretch_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => m.stretch z.1 z.2) (t, x)
  stretch_pos : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, 0 < m.stretch t x
  stretch_measure : ∀ t ∈ Icc a b, g.surfaceMeasure t =
    Measure.map (g.position t) ((g.surfaceMeasure g.referenceTime).withDensity
      (fun y => ENNReal.ofReal (m.stretch t (g.position t y) / m.stretch g.referenceTime y)))
  entropy_integrable : ∀ s t, t ∈ Icc a b →
    IntegrableOn (fun x => m.entropy (m.concentration s t x)) (g.region s t)
  field_integrable : ∀ s t, t ∈ Icc a b →
    IntegrableOn (fun x => ‖gradient (m.potential s t) x‖ ^ 2) (g.region s t)
  capacitor_integrable : ∀ t ∈ Icc a b,
    Integrable (fun x => m.capacitance (m.stretch t x) * jump (fun s => m.potential s t x) ^ 2)
      (g.surfaceMeasure t)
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

/-- The equations of the charged model on `[a, b]`, except the membrane force balance. For `t` in
`(a, b)`: in each fluid region, the Nernst–Planck equation with advection
`∂ₜcₖ + ∇·(cₖ u) = ∇·((cₖ Dₖ / (k_B T)) ∇μₖ)` with the electrochemical potentials `μₖ`, the Poisson
equation `-ε Δφ = ∑ₖ q zₖ cₖ`, Stokes flow with the electrostatic body force
`η Δu - ∇p - (∑ₖ q zₖ cₖ) ∇φ = 0` and incompressibility `∇·u = 0`; on the membrane, on both faces,
ion conservation `Jₖ·n = cₖ (w·n) + jₖ + aₖ` with the charged fluxes `Jₖ`, the capacitor condition
`-ε ∂ₙφ = C_m(Q) [φ]`, osmotic slip `u - w = j_w n` with `w` the membrane velocity, and the elastic
variation `d/dt E(configuration) = -∫ F·w dS`; on the outer wall, no extracellular ion flux
`Jₖ·ν = 0`, the Neumann condition `∂_ν φ = 0` and no slip `u = 0`. For `t` in `[a, b]`, the
passivity inequalities `[μₖ] jₖ ≥ 0` and `[ψ] j_w ≥ 0` hold on the membrane, with the water
potential `ψ` of the uncharged model.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Eqs. (2.4)–(2.6), (2.13), (2.14), (2.16) and (3.1)–(3.3), (3.7),
and the outer boundary conditions of Theorem 3.1, https://doi.org/10.48550/arXiv.1101.5193. The
source takes one diffusion coefficient per ion; here it may differ between the two sides. -/
structure ElectroMembraneEquations (m : ElectroModel g N) (a b : ℝ) : Prop where
  nernst_planck : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t → ∀ k,
    deriv (fun r => m.concentration s r x k) t +
        spatialDivergence (fun y => m.concentration s t y k • m.velocity s t y) x =
      spatialDivergence (fun y =>
        (m.concentration s t y k * m.diffusion s k / m.thermalEnergy) •
          gradient (fun z => m.electrochemicalPotential s t z k) y) x
  poisson : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    -(m.permittivity * Laplacian.laplacian (m.potential s t) x) = m.chargeDensity s t x
  stokes : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    m.viscosity • Laplacian.laplacian (m.velocity s t) x - gradient (m.pressure s t) x -
      m.chargeDensity s t x • gradient (m.potential s t) x = 0
  incompressible : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    spatialDivergence (m.velocity s t) x = 0
  ion_conservation : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s k,
    inner ℝ (m.soluteFlux s t x k) (g.normal t x) =
      m.concentration s t x k * inner ℝ (g.membraneVelocity t x) (g.normal t x) +
        m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k
  ion_passive : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, ∀ k,
    0 ≤ jump (fun s => m.electrochemicalPotential s t x k) * m.passiveSoluteFlux t x k
  capacitor : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s,
    -(m.permittivity * inner ℝ (gradient (m.potential s t) x) (g.normal t x)) =
      m.capacitance (m.stretch t x) * jump (fun s => m.potential s t x)
  elastic_variation : ∀ t ∈ Ioo a b,
    HasDerivAt (fun r => m.elasticEnergy (g.configuration r))
      (-(∫ x, inner ℝ (m.elasticForce t x) (g.membraneVelocity t x)
        ∂g.surfaceMeasure t)) t
  osmotic_slip : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s,
    m.velocity s t x - g.membraneVelocity t x = m.waterFlux t x • g.normal t x
  water_passive : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    0 ≤ jump (fun s => m.waterPotential s t x) * m.waterFlux t x
  outer_ion_noFlux : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain, ∀ k,
    inner ℝ (m.soluteFlux 1 t x k) (g.outerNormal x) = 0
  outer_neumann : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain,
    inner ℝ (gradient (m.potential 1 t) x) (g.outerNormal x) = 0
  outer_noSlip : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain, m.velocity 1 t x = 0

/-- The proposition that, on `[a, b]`: at every interior time
`d/dt (G_S + E_elas + E_elec) = -I_p - J_p - J_a`; the bulk and membrane passive dissipations are
nonnegative at every time; and, if every active ion flux vanishes on the membrane, the total free
energy is nonincreasing on `[a, b]`, endpoints included.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Theorem 3.1 and Eq. (3.15), with the sign of `J_p` as noted after
Eq. (2.21), https://doi.org/10.48550/arXiv.1101.5193. -/
def ElectroModel.FreeEnergyLaw (m : ElectroModel g N) (a b : ℝ) : Prop :=
  (∀ t ∈ Ioo a b,
    HasDerivAt m.totalFreeEnergy
      (-m.bulkDissipation t - m.passiveDissipation t - m.activePower t) t) ∧
  (∀ t ∈ Icc a b, 0 ≤ m.bulkDissipation t) ∧
  (∀ t ∈ Icc a b, 0 ≤ m.passiveDissipation t) ∧
  ((∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, ∀ k, m.activeSoluteFlux t x k = 0) →
    AntitoneOn m.totalFreeEnergy (Icc a b))

/-- **Electro-osmotic free energy identity.** For finitely many ions in an incompressible Stokes
fluid separated by a smooth moving elastic membrane that carries a capacitance, with smooth fields
satisfying the equations of the charged model (`ElectroMembraneEquations`):

1. if the membrane force balance `[(Σ_m + Σ_e) n] = F_elas + F_cap` holds at every interior time,
   with the mechanical stress `Σ_m`, the Maxwell stress `Σ_e`, the elastic force `F_elas` and the
   capacitive force `F_cap`, the free energy law holds: `d/dt (G_S + E_elas + E_elec) =
   -I_p - J_p - J_a`, both passive dissipations are nonnegative, and without active fluxes the
   total free energy is nonincreasing;
2. the same holds for an area-incompressible membrane, `Q = 1` on the membrane at all times, if the
   force balance is `[(Σ_m + Σ_e) n] = F_elas + λ κ_Γ n - ∇_Γ λ` for a surface pressure `λ = lam`
   smooth near the membrane.

The chemical potentials are electrochemical, `μₖ = ∂ω/∂cₖ + q zₖ φ`, in the ion fluxes and in
`I_p`, `J_p` and `J_a`, while the water potential keeps its uncharged form. Diffusion coefficients
may differ between the two regions, as in the uncharged framework.

The source's smooth-solution assumptions are expressed (`SmoothGeometry`, `ElectroSmoothFields`)
by regular level sets, a smooth material parametrization, smooth one-sided field extensions, an
open entropy domain, nonnegative concentrations and diffusion coefficients, positive viscosity and
thermal energy, a smooth capacitance law, a positive smooth stretch measured against a fixed rest
configuration through the surface measures, integrable densities, and continuity of the total free
energy on `[a, b]`.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and
its Energetic Structure" (2011), Section 3, Theorem 3.1, Eqs. (3.9)–(3.12) and (3.15),
https://doi.org/10.48550/arXiv.1101.5193. The source takes one diffusion coefficient per ion and a
hyperelastic membrane; the source does not prove the identity for diffusion coefficients that
differ between the two regions or for an elastic energy given only through its power identity. -/
theorem_wanted electro_osmotic_free_energy_identity (g : Geometry) (N : ℕ) (m : ElectroModel g N)
    (a b : ℝ) (hab : a < b) (hgeometry : SmoothGeometry g a b)
    (hfields : ElectroSmoothFields m a b) (hequations : ElectroMembraneEquations m a b) :
    ((∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t,
        jump (fun s => (m.stress s t x + m.maxwellStress s t x) (g.normal t x)) =
          m.elasticForce t x + m.capacitiveForce t x) →
      m.FreeEnergyLaw a b) ∧
    ((∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, m.stretch t x = 1) →
      ∀ lam : ℝ → Space → ℝ,
        (∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
          ContDiffAt ℝ ∞ (fun z : ℝ × Space => lam z.1 z.2) (t, x)) →
        (∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t,
          jump (fun s => (m.stress s t x + m.maxwellStress s t x) (g.normal t x)) =
            m.elasticForce t x + (lam t x * curvature g t x) • g.normal t x -
              surfaceGradient g t (lam t) x) →
        m.FreeEnergyLaw a b)

end WantedExt.Biology.ElectroOsmoticFreeEnergyWanted
