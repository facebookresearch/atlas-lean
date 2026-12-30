/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.WindingNumber
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import PhyslibExt.FluidDynamics.VorticityEquation

/-! # The Aharonov–Bohm phase

The holonomy of a curl-free vector potential, its behavior under gauge transformations, and the
phase due to the magnetic flux of an impenetrable solenoid.
-/

open MeasureTheory Set

namespace WantedExt.Physics.AharonovBohmPhase

/-- The line integral of a vector potential along a path. -/
@[expose] public noncomputable def circulation
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x y : EuclideanSpace ℝ (Fin 3)} (γ : Path x y) : ℝ :=
  ∫ᶜ z in γ, innerSL ℝ (A z)

/-- The quantum phase factor associated with a charged particle following a path. -/
@[expose] public noncomputable def phase (q ℏ : ℝ)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x y : EuclideanSpace ℝ (Fin 3)} (γ : Path x y) : ℂ :=
  Complex.exp (Complex.I * ((q * circulation A γ / ℏ : ℝ) : ℂ))

/-- Two paths are homotopic with endpoints fixed through paths lying in `Ω`. -/
@[expose] public def HomotopicIn (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {x y : EuclideanSpace ℝ (Fin 3)}
    (γ₁ γ₂ : Path x y) : Prop :=
  ∃ H : γ₁.Homotopy γ₂, ∀ s t : unitInterval, H (s, t) ∈ Ω

/-- The projection of three-dimensional space to the transverse complex plane. -/
@[expose] public noncomputable def xyProjection (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

/-- The transverse projection of a path. -/
@[expose] public noncomputable def xyPath {x y : EuclideanSpace ℝ (Fin 3)} (γ : Path x y) :
    Path (xyProjection x) (xyProjection y) :=
  γ.map (by unfold xyProjection; fun_prop)

/-- A closed path winds `n` times around the `z`-axis. -/
@[expose] public def HasAxisWinding {x : EuclideanSpace ℝ (Fin 3)} (γ : Path x x) (n : ℤ) : Prop :=
  Complex.windingNumber (xyPath γ) 0 = (n : ℂ)

/-- The exterior of an impenetrable cylindrical solenoid of radius `R₀`. -/
@[expose] public def solenoidExterior (R₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | R₀ ^ 2 < x 0 ^ 2 + x 1 ^ 2}

/-- An axial magnetic field with transverse profile `Bz`. -/
@[expose] public noncomputable def axialField (Bz : ℝ × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, Bz (x 0, x 1)]

/-- The magnetic flux through a transverse plane. -/
@[expose] public noncomputable def magneticFlux (Bz : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, Bz p

/-- **Aharonov–Bohm phase as the holonomy of the vector potential.**

Let `Ω ⊆ ℝ³` be open and let the `C¹` vector potential `A` have zero curl there. The phase of a
piecewise `C¹` path is invariant under fixed-endpoint homotopies in `Ω`. On a simply connected
open subset, `A` is the gradient of a `C²` scalar potential and the phase depends only on its
endpoint difference. Adding the gradient of a single-valued `C²` gauge function changes an open
path phase only by the endpoint factor and leaves every closed-loop phase unchanged.

For a global `C¹` vector potential whose curl is an axial field supported inside a cylinder, the
circulation around an exterior loop of winding number `n` is `n` times the total magnetic flux.
Two exterior paths such that `γ₁` followed by the reverse of `γ₂` winds once around the axis
therefore have relative phase `exp (i q Φ / ℏ)`. Under the ideal model in which each field-free
partial amplitude is multiplied by its path phase, the interference pattern is unchanged exactly
when `q Φ / (2πℏ)` is an integer. The magnetic field, and hence the Lorentz force, vanishes on the
exterior; the local classical force law there is independent of the enclosed flux, and `C²`
trajectories with the same initial position and velocity coincide throughout their common time
interval.

Sources: Y. Aharonov and D. Bohm, "Significance of electromagnetic potentials in the quantum
theory", *Physical Review* 115 (1959), 485–491, https://doi.org/10.1103/PhysRev.115.485;
W. Ehrenberg and R. E. Siday, "The refractive index in electron optics and the principles of
dynamics", *Proceedings of the Physical Society B* 62 (1949), 8–21,
https://doi.org/10.1088/0370-1301/62/1/303; T. T. Wu and C. N. Yang, "Concept of nonintegrable
phase factors and global formulation of gauge fields", *Physical Review D* 12 (1975), 3845–3857,
https://doi.org/10.1103/PhysRevD.12.3845; A. Tonomura et al., "Evidence for Aharonov-Bohm effect
with magnetic field completely shielded from electron wave", *Physical Review Letters* 56 (1986),
792–795, https://doi.org/10.1103/PhysRevLett.56.792. -/
public theorem_wanted aharonov_bohm_phase
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsOpen Ω)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hA : ContDiffOn ℝ 1 A Ω)
    (hcurl : ∀ x ∈ Ω, euclideanCurl A x = 0)
    (q ℏ : ℝ) (hℏ : 0 < ℏ) :
    (∀ {x y : EuclideanSpace ℝ (Fin 3)} (γ₁ γ₂ : Path x y),
      γ₁.IsPiecewiseC1 → γ₂.IsPiecewiseC1 →
      range γ₁ ⊆ Ω → range γ₂ ⊆ Ω → HomotopicIn Ω γ₁ γ₂ →
      phase q ℏ A γ₁ = phase q ℏ A γ₂) ∧
    (∀ (W : Set (EuclideanSpace ℝ (Fin 3))), IsOpen W → W ⊆ Ω → IsSimplyConnected W →
      ∃ potential : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ 2 potential W ∧
        (∀ x ∈ W, A x = gradient potential x) ∧
        ∀ {x y : EuclideanSpace ℝ (Fin 3)} (γ : Path x y), γ.IsPiecewiseC1 → range γ ⊆ W →
          phase q ℏ A γ =
            Complex.exp (Complex.I * ((q * (potential y - potential x) / ℏ : ℝ) : ℂ))) ∧
    (∀ (χ : EuclideanSpace ℝ (Fin 3) → ℝ), ContDiffOn ℝ 2 χ Ω →
      let A' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => A x + gradient χ x
      (∀ {x y : EuclideanSpace ℝ (Fin 3)} (γ : Path x y), γ.IsPiecewiseC1 → range γ ⊆ Ω →
        phase q ℏ A' γ =
          Complex.exp (Complex.I * ((q * (χ y - χ x) / ℏ : ℝ) : ℂ)) * phase q ℏ A γ) ∧
      ∀ {x : EuclideanSpace ℝ (Fin 3)} (γ : Path x x), γ.IsPiecewiseC1 → range γ ⊆ Ω →
        phase q ℏ A' γ = phase q ℏ A γ) ∧
    ∀ (R₀ : ℝ) (hR₀ : 0 < R₀) (Bz : ℝ × ℝ → ℝ),
      (∀ p : ℝ × ℝ, R₀ ^ 2 < p.1 ^ 2 + p.2 ^ 2 → Bz p = 0) →
      ∀ (Afull : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 Afull →
        (∀ x, euclideanCurl Afull x = axialField Bz x) →
        let Φ : ℝ := magneticFlux Bz
        (∀ {x : EuclideanSpace ℝ (Fin 3)} (γ : Path x x) (n : ℤ), γ.IsPiecewiseC1 →
          range γ ⊆ solenoidExterior R₀ → HasAxisWinding γ n →
          circulation Afull γ = (n : ℝ) * Φ) ∧
        (∀ {x y : EuclideanSpace ℝ (Fin 3)} (γ₁ γ₂ : Path x y),
          γ₁.IsPiecewiseC1 → γ₂.IsPiecewiseC1 →
          range γ₁ ⊆ solenoidExterior R₀ → range γ₂ ⊆ solenoidExterior R₀ →
          HasAxisWinding (γ₁.trans γ₂.symm) 1 →
          phase q ℏ Afull γ₁ / phase q ℏ Afull γ₂ =
            Complex.exp (Complex.I * ((q * Φ / ℏ : ℝ) : ℂ)) ∧
          ((∀ ψ₁ ψ₂ : ℂ,
            ‖phase q ℏ Afull γ₁ * ψ₁ + phase q ℏ Afull γ₂ * ψ₂‖ = ‖ψ₁ + ψ₂‖) ↔
            ∃ n : ℤ, q * Φ / (2 * Real.pi * ℏ) = n)) ∧
        (∀ x ∈ solenoidExterior R₀, axialField Bz x = 0 ∧
          ∀ v : EuclideanSpace ℝ (Fin 3),
            q • WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp (axialField Bz x))) = 0) ∧
        ∀ (Bz' : ℝ × ℝ → ℝ),
          (∀ p : ℝ × ℝ, R₀ ^ 2 < p.1 ^ 2 + p.2 ^ 2 → Bz' p = 0) →
          (∀ x ∈ solenoidExterior R₀, ∀ v : EuclideanSpace ℝ (Fin 3),
            q • WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp (axialField Bz x))) =
              q • WithLp.toLp 2 (crossProduct (WithLp.ofLp v) (WithLp.ofLp (axialField Bz' x)))) ∧
          ∀ (m : ℝ), 0 < m → ∀ (J : Set ℝ), IsOpen J → J.OrdConnected →
            ∀ t₀ ∈ J, ∀ (r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)),
              ContDiffOn ℝ 2 r₁ J → ContDiffOn ℝ 2 r₂ J →
              (∀ t ∈ J, r₁ t ∈ solenoidExterior R₀ ∧ r₂ t ∈ solenoidExterior R₀) →
              (∀ t ∈ J,
                m • deriv (deriv r₁) t =
                  q • WithLp.toLp 2 (crossProduct (WithLp.ofLp (deriv r₁ t))
                    (WithLp.ofLp (axialField Bz (r₁ t)))) ∧
                m • deriv (deriv r₂) t =
                  q • WithLp.toLp 2 (crossProduct (WithLp.ofLp (deriv r₂ t))
                    (WithLp.ofLp (axialField Bz' (r₂ t))))) →
              r₁ t₀ = r₂ t₀ → deriv r₁ t₀ = deriv r₂ t₀ →
              ∀ t ∈ J, r₁ t = r₂ t

end WantedExt.Physics.AharonovBohmPhase
