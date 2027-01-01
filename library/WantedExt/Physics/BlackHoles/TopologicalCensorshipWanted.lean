/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Path

/-! # Friedman–Schleich–Witt topological censorship

Asymptotic flatness is a conformal completion in coordinates: an open set `W ⊆ ℝ⁴` with a
smooth Lorentzian metric `ḡ` and a conformal factor `Ω` such that the physical spacetime is
`M = {Ω > 0}` with metric `g = Ω⁻² ḡ`, and null infinity is `𝓘 = {Ω = 0}` with `dΩ ≠ 0`,
split into `𝓘⁺` and `𝓘⁻`. The completed spacetime is `M̄ = {Ω ≥ 0} ∩ W`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The completed spacetime `M̄ = {x ∈ W | Ω x ≥ 0}` of a conformal completion. -/
def bhConformalClosure (W : Set (Fin 4 → ℝ)) (Ω : (Fin 4 → ℝ) → ℝ) : Set (Fin 4 → ℝ) :=
  {x | x ∈ W ∧ 0 ≤ Ω x}

/-- `J` (with covariant derivative `J'`) is a Jacobi field along the geodesic `γ` with velocity
`v` on `s`: `dJⁱ/dt = J'ⁱ - Γⁱⱼₖ vʲ Jᵏ` (so `D J = J'`) and
`dJ'ⁱ/dt = -Γⁱⱼₖ vʲ J'ᵏ - Rⁱⱼₖₗ vʲ Jᵏ vˡ` (so `D J' = -R(J, v) v`). -/
def bhIsJacobiFieldOn (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (γ v J J' : ℝ → Fin 4 → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt J
      (fun i => J' t i - ∑ j, ∑ k, coordChristoffel g (γ t) i j k * v t j * J t k) s t ∧
    HasDerivWithinAt J' (fun i => -∑ j, ∑ k, coordChristoffel g (γ t) i j k * v t j * J' t k -
      ∑ j, ∑ k, ∑ l, coordRiemann g (γ t) i j k l * v t j * J t k * v t l) s t

/-- A signal from `p` to `q` that leaves `U`: a future timelike `C¹` curve `γ : [0, 1] → M̄` with
`γ 0 = p` and `γ 1 = q` that is not contained in `U`. -/
def bhSignalLeaves (gbar : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (τ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (Mbar U : Set (Fin 4 → ℝ)) (p q : Fin 4 → ℝ) : Prop :=
  ∃ γ : ℝ → Fin 4 → ℝ, bhIsFutureTimelikeCurveOn gbar τ γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Mbar) ∧ γ 0 = p ∧ γ 1 = q ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ U

/-- `r` is a time coordinate on the end `I` of null infinity: `I` is homeomorphic to `ℝ × S²` with
first coordinate `r`, and `r` increases strictly along every future causal `C¹` curve in `I`. -/
def bhIsEndTime (gbar : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (τ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (I : Set (Fin 4 → ℝ)) (r : (Fin 4 → ℝ) → ℝ) : Prop :=
  (∃ e : I ≃ₜ ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ x : I, (e x).1 = r x) ∧
    ∀ γ : ℝ → Fin 4 → ℝ, bhIsFutureCausalCurveOn gbar τ γ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ I) → r (γ 0) < r (γ 1)

/-- **Topological censorship (Friedman–Schleich–Witt 1993; Galloway 1995).** Let
`(W, ḡ, Ω)` be a conformal completion with physical spacetime `M = {Ω > 0}`, metric
`g = Ω⁻² ḡ`, and null infinity `𝓘 = 𝓘⁺ ∪ 𝓘⁻ = {Ω = 0}` (`dΩ` is null and not zero there),
time-oriented by a smooth field `τ`. The two parts are the future and the past end: `τ(Ω) < 0` on
`𝓘⁺` and `τ(Ω) > 0` on `𝓘⁻`, and each is homeomorphic to `ℝ × S²`, with the retarded time `u` on
`𝓘⁺` and the advanced time `v` on `𝓘⁻` as first coordinates, increasing to the future. Assume that
`(M, g)` is globally hyperbolic, that `𝓘` has a simply connected neighbourhood `U` in `M̄ = M ∪ 𝓘`
with `U ∩ M` in the domain of outer communications `D = I⁻(𝓘⁺) ∩ I⁺(𝓘⁻)`, and that every complete
null geodesic of `(M, g)` contains a pair of conjugate points (as follows from the averaged null
energy condition and the null generic condition).

Assume also the following form of asymptotic flatness at spatial infinity, which is the early end
`u → -∞` of `𝓘⁺` and the late end `v → ∞` of `𝓘⁻`. Consider the signals from `𝓘⁻` to `𝓘⁺` that leave
`U`. Those that start after a given advanced time do not arrive before some retarded time, and
those that arrive before a given retarded time do not start after some advanced time. (Close to a
flat end such a signal has to cross the inner region, so it arrives at `u ≥ v - C`.) Without this
assumption the statement fails: in the flat spacetime `ℝ × S¹ × ℝ²` two short pieces of light cones
can serve as `𝓘⁻` and `𝓘⁺`, no null geodesic of the region between them is complete, and signals can
wind around the circle.

Then every causal curve in `M̄` from `𝓘⁻` to `𝓘⁺` (a path
in `M̄` whose interior is a future causal `C¹` curve in `M`) is homotopic with endpoints fixed to a
path in `U`, and the domain of outer communications `D` is simply connected.

Sources: J. L. Friedman, K. Schleich and D. M. Witt, Topological censorship, Phys. Rev. Lett. 71
(1993), 1486–1489, erratum 75 (1995), 1872; G. J. Galloway, On the topology of the domain of
outer communication, Class. Quantum Grav. 12 (1995), L99. -/
public theorem_wanted topological_censorship
    (W : Set (Fin 4 → ℝ)) (gbar : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (Ω : (Fin 4 → ℝ) → ℝ) (τ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hg : bhIsSmoothLorentzianOn gbar W) (hΩ : ContDiffOn ℝ ∞ Ω W)
    (hτs : ∀ i, ContDiffOn ℝ ∞ (fun x => τ x i) W)
    (hτ : ∀ x ∈ W, Matrix.toBilin' (gbar x) (τ x) (τ x) < 0)
    (Iplus Iminus : Set (Fin 4 → ℝ))
    (hscri : {x ∈ W | Ω x = 0} = Iplus ∪ Iminus) (hdisj : Disjoint Iplus Iminus)
    (hdΩ : ∀ x ∈ W, Ω x = 0 → bhGrad Ω x ≠ 0 ∧
      Matrix.toBilin' (gbar x)⁻¹ (bhGrad Ω x) (bhGrad Ω x) = 0)
    (hplus : ∀ x ∈ Iplus, ∑ i, τ x i * pd i Ω x < 0)
    (hminus : ∀ x ∈ Iminus, 0 < ∑ i, τ x i * pd i Ω x)
    (uret vadv : (Fin 4 → ℝ) → ℝ) (hu : bhIsEndTime gbar τ Iplus uret)
    (hv : bhIsEndTime gbar τ Iminus vadv)
    (hGH : ∃ S, bhIsCauchySurfaceIn (fun x => (Ω x ^ 2)⁻¹ • gbar x) τ {x ∈ W | 0 < Ω x} S)
    (U : Set (Fin 4 → ℝ)) (hUo : ∃ O, IsOpen O ∧ U = O ∩ bhConformalClosure W Ω)
    (hUscri : {x ∈ W | Ω x = 0} ⊆ U) (hUsc : SimplyConnectedSpace U)
    (hUD : U ∩ {x | 0 < Ω x} ⊆ bhChronoPast gbar τ (bhConformalClosure W Ω) Iplus ∩
      bhChronoFuture gbar τ (bhConformalClosure W Ω) Iminus)
    (hstart : ∀ a : ℝ, ∃ b : ℝ, ∀ p ∈ Iminus, ∀ q ∈ Iplus,
      bhSignalLeaves gbar τ (bhConformalClosure W Ω) U p q → a ≤ vadv p → b ≤ uret q)
    (harrive : ∀ a : ℝ, ∃ b : ℝ, ∀ p ∈ Iminus, ∀ q ∈ Iplus,
      bhSignalLeaves gbar τ (bhConformalClosure W Ω) U p q → uret q ≤ a → vadv p ≤ b)
    (hconj : ∀ γ v : ℝ → Fin 4 → ℝ, (∀ t, γ t ∈ {x ∈ W | 0 < Ω x}) →
      bhIsGeodesicOn (fun x => (Ω x ^ 2)⁻¹ • gbar x) γ v univ → v 0 ≠ 0 →
      Matrix.toBilin' (gbar (γ 0)) (v 0) (v 0) = 0 →
      ∃ (J J' : ℝ → Fin 4 → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ ∧
        bhIsJacobiFieldOn (fun x => (Ω x ^ 2)⁻¹ • gbar x) γ v J J' univ ∧
        J t₁ = 0 ∧ J t₂ = 0 ∧ ∃ t ∈ Ioo t₁ t₂, J t ≠ 0) :
    let Mbar := bhConformalClosure W Ω
    (∀ (a b : Mbar) (p : Path a b), (a : Fin 4 → ℝ) ∈ Iminus → (b : Fin 4 → ℝ) ∈ Iplus →
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < Ω (p.extend t : Fin 4 → ℝ)) →
      bhIsFutureCausalCurveOn gbar τ (fun t => (p.extend t : Fin 4 → ℝ)) (Ioo 0 1) →
      ∃ p' : Path a b, (∀ t, (p' t : Fin 4 → ℝ) ∈ U) ∧ p.Homotopic p') ∧
    let D := bhChronoPast gbar τ Mbar Iplus ∩ bhChronoFuture gbar τ Mbar Iminus ∩ {x | 0 < Ω x}
    D.Nonempty → SimplyConnectedSpace ↥D

end WantedExt.Physics.BlackHoles
