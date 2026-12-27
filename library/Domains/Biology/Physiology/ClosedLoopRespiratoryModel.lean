/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A closed-loop model of respiratory rhythm, lung oxygen and chemosensory feedback

The model's parameters and state, the steady-state gates and gate time constants of its
pacemaker, the predicate saying that a trajectory follows a vector field, and the closed-loop
vector field itself.

## Implementation notes

The specification of `closedLoopRespiratoryField` gives every component of the vector field at
each state with positive lung volume and arterial oxygen pressure: six components directly, and
the membrane component through its product with the capacitance `C`. The field is the one whose
components are those right-hand sides at every state, the membrane one divided by `C`, which is
positive. The alveolar component uses the lung-volume component, which is computed first.
-/

@[expose] public section

namespace WantedExt.Biology.ClosedLoopRespiratoryModelWanted

open MathlibExt.Biology.Dynamics.GoldbeterKoshland

/-- Parameters of the closed-loop respiratory model: real numbers C, gK, gNaP, gNa, gL, ra, rd,
Tmax, Kp, E₁, E₂, vol₀, τLB, ζ, η, β, M, φ, σg, R, Tbody, K, c, τn, τh, EK, ENa, EL, Etonic, VT,
Pext, θg, θn, θh, θp, θm, σn, σh, σp and σm, of which C, gK, gNaP, gNa, gL, ra, rd, Tmax, Kp, E₁,
E₂, vol₀, τLB, ζ, η, β, M, φ, σg, R, Tbody, K, c, τn and τh are positive and the slopes σn, σh, σp
and σm are nonzero. The tonic conductance is not a parameter: the oxygen feedback supplies it. -/
structure Parameters where
  C : ℝ
  gK : ℝ
  gNaP : ℝ
  gNa : ℝ
  gL : ℝ
  ra : ℝ
  rd : ℝ
  Tmax : ℝ
  Kp : ℝ
  E₁ : ℝ
  E₂ : ℝ
  vol₀ : ℝ
  τLB : ℝ
  ζ : ℝ
  η : ℝ
  β : ℝ
  M : ℝ
  φ : ℝ
  σg : ℝ
  R : ℝ
  Tbody : ℝ
  K : ℝ
  c : ℝ
  τn : ℝ
  τh : ℝ
  EK : ℝ
  ENa : ℝ
  EL : ℝ
  Etonic : ℝ
  VT : ℝ
  Pext : ℝ
  θg : ℝ
  θn : ℝ
  θh : ℝ
  θp : ℝ
  θm : ℝ
  σn : ℝ
  σh : ℝ
  σp : ℝ
  σm : ℝ
  positive : ∀ x ∈ [C, gK, gNaP, gNa, gL, ra, rd, Tmax, Kp, E₁, E₂, vol₀,
    τLB, ζ, η, β, M, φ, σg, R, Tbody, K, c, τn, τh], 0 < x
  slopes_ne_zero : ∀ σ ∈ [σn, σh, σp, σm], σ ≠ 0

/-- Membrane potential, two gates, motor activation, lung volume, and the alveolar and
arterial oxygen partial pressures, respectively. -/
structure State where
  V : ℝ
  n : ℝ
  h : ℝ
  α : ℝ
  volL : ℝ
  PA : ℝ
  Pa : ℝ

/-- The steady-state gate `x∞(V) = 1 / (1 + exp((V - θ) / σ))` for a threshold `θ` and a nonzero
slope `σ`. -/
noncomputable def gateInfinity (V θ σ : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V - θ) / σ))

/-- The gate time constant `τ(V) = τbar / cosh((V - θ) / (2 σ))` for a threshold `θ`, a nonzero
slope `σ` and a positive maximal time scale `τbar`. -/
noncomputable def gateTime (V θ σ τbar : ℝ) : ℝ :=
  τbar / Real.cosh ((V - θ) / (2 * σ))

/-- A trajectory follows the vector field at every time in `times`, staying in the domain
of positive lung volume and arterial oxygen pressure. -/
def IsSolution (F : State → State) (z : ℝ → State) (times : Set ℝ) : Prop :=
  ∀ t ∈ times, 0 < (z t).volL ∧ 0 < (z t).Pa ∧
    HasDerivAt (fun u => (z u).V) (F (z t)).V t ∧
    HasDerivAt (fun u => (z u).n) (F (z t)).n t ∧
    HasDerivAt (fun u => (z u).h) (F (z t)).h t ∧
    HasDerivAt (fun u => (z u).α) (F (z t)).α t ∧
    HasDerivAt (fun u => (z u).volL) (F (z t)).volL t ∧
    HasDerivAt (fun u => (z u).PA) (F (z t)).PA t ∧
    HasDerivAt (fun u => (z u).Pa) (F (z t)).Pa t

/-- The closed-loop respiratory vector field: one bursting pre-Bötzinger pacemaker drives
motor activation and lung volume, lung-to-blood and blood-to-tissue fluxes determine arterial
oxygen, and arterial oxygen controls the tonic excitatory conductance. Its seven components
are the time derivatives in `IsSolution`; the membrane equation retains the capacitance `C`.
Alveolar mixing occurs only during expansion, using the positive part of the volume derivative.
Hemoglobin saturation reuses `hill c K Pa`; `deriv (hill c K) Pa` differentiates with respect
to arterial pressure, not time. `Tbody` denotes body temperature, distinct from transmitter `T`.
All restrictions in `Parameters` and the positive-volume/positive-pressure domain are those
of the page; thresholds, reversal potentials, and inspired pressure are unrestricted reals.

Source: C. O. Diekman, P. J. Thomas and C. G. Wilson, "Eupnea, tachypnea, and autoresuscitation
in a closed-loop respiratory control model", Journal of Neurophysiology 118(4) (2017),
2194–2215, Methods, "Model Equations", Equations (1)–(22),
https://doi.org/10.1152/jn.00170.2017. -/
noncomputable def closedLoopRespiratoryField (p : Parameters) :
    {F : State → State // ∀ s : State, 0 < s.volL → 0 < s.Pa →
      let gtonic := p.φ * (1 - Real.tanh ((s.Pa - p.θg) / p.σg))
      let IK := p.gK * s.n ^ 4 * (s.V - p.EK)
      let INaP := p.gNaP * gateInfinity s.V p.θp p.σp * s.h * (s.V - p.ENa)
      let INa := p.gNa * (gateInfinity s.V p.θm p.σm) ^ 3 * (1 - s.n) * (s.V - p.ENa)
      let IL := p.gL * (s.V - p.EL)
      let Itonic := gtonic * (s.V - p.Etonic)
      let T := p.Tmax / (1 + Real.exp (-(s.V - p.VT) / p.Kp))
      let Sa := hill p.c p.K s.Pa
      let JLB := (s.PA - s.Pa) / p.τLB * s.volL / (p.R * p.Tbody)
      let JBT := p.M * p.ζ * (p.β * s.Pa + p.η * Sa)
      p.C * (F s).V = -IK - INaP - INa - IL - Itonic ∧
      (F s).n = (gateInfinity s.V p.θn p.σn - s.n) /
        gateTime s.V p.θn p.σn p.τn ∧
      (F s).h = (gateInfinity s.V p.θh p.σh - s.h) /
        gateTime s.V p.θh p.σh p.τh ∧
      (F s).α = p.ra * T * (1 - s.α) - p.rd * s.α ∧
      (F s).volL = p.E₁ * s.α - p.E₂ * (s.volL - p.vol₀) ∧
      (F s).PA = (p.Pext - s.PA) / s.volL * max ((F s).volL) 0 -
        (s.PA - s.Pa) / p.τLB ∧
      (F s).Pa = (JLB - JBT) / (p.ζ * (p.β + p.η * deriv (hill p.c p.K) s.Pa))} :=
  ⟨fun s =>
    let gtonic := p.φ * (1 - Real.tanh ((s.Pa - p.θg) / p.σg))
    let IK := p.gK * s.n ^ 4 * (s.V - p.EK)
    let INaP := p.gNaP * gateInfinity s.V p.θp p.σp * s.h * (s.V - p.ENa)
    let INa := p.gNa * (gateInfinity s.V p.θm p.σm) ^ 3 * (1 - s.n) * (s.V - p.ENa)
    let IL := p.gL * (s.V - p.EL)
    let Itonic := gtonic * (s.V - p.Etonic)
    let T := p.Tmax / (1 + Real.exp (-(s.V - p.VT) / p.Kp))
    let Sa := hill p.c p.K s.Pa
    let JLB := (s.PA - s.Pa) / p.τLB * s.volL / (p.R * p.Tbody)
    let JBT := p.M * p.ζ * (p.β * s.Pa + p.η * Sa)
    let volL' := p.E₁ * s.α - p.E₂ * (s.volL - p.vol₀)
    { V := (-IK - INaP - INa - IL - Itonic) / p.C
      n := (gateInfinity s.V p.θn p.σn - s.n) / gateTime s.V p.θn p.σn p.τn
      h := (gateInfinity s.V p.θh p.σh - s.h) / gateTime s.V p.θh p.σh p.τh
      α := p.ra * T * (1 - s.α) - p.rd * s.α
      volL := volL'
      PA := (p.Pext - s.PA) / s.volL * max volL' 0 - (s.PA - s.Pa) / p.τLB
      Pa := (JLB - JBT) / (p.ζ * (p.β + p.η * deriv (hill p.c p.K) s.Pa)) },
    fun _ _ _ =>
      ⟨mul_div_cancel₀ _ (p.positive p.C (by simp)).ne', rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end WantedExt.Biology.ClosedLoopRespiratoryModelWanted
