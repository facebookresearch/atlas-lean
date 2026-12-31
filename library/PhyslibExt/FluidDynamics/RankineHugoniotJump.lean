/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.Shock.System
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Rankine–Hugoniot jump condition

Weak conservation across a regular shock is equivalent to the interior PDE and trace balance.

## i. Overview

The spatial fluxes and the state form a space-time row for each equation.
Compact scalar tests detect the divergence on each open side and the difference
between the two normal fluxes on the surface. Only continuity of the traces is
needed up to this surface. No derivative there is used.

The requested dimension, time slab and open state domain hypotheses are kept in
the public statement. Nonvanishing of the spatial gradient already supplies a
transverse direction at every shock point. Interior tests avoid time boundaries,
and composition with the flux only needs the stated range and regularity.

## ii. Key results

* `WantedExt.Physics.rankine_hugoniot_jump_condition` characterizes weak solutions
  by the classical equations off the surface and the normalized jump relation on it.

## iii. Table of contents

* A. Space-time geometry, weak tests and Euler flux definitions
* B. Equivalence of weak conservation and the jump condition

## iv. References

M. Lukáčová-Medviďová, *Numerical Modelling in Computational Fluid Dynamics*,
Technical University Hamburg-Harburg, Definition 2.1.19 and Theorem 2.1.20,
PDF p. 30, for the multidimensional space-time balance. The notes leave the
proof as an exercise. The public statement below keeps its original references.
-/

@[expose] public section

/-! ## A. Space-time geometry, weak tests and Euler flux definitions -/

open Set
open scoped ContDiff

namespace WantedExt.Physics

/-- Space-time `ℝᵈ × ℝ`, with space points in `EuclideanSpace ℝ (Fin d)`. -/
public abbrev ShockSpacetime (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

/-- State space `ℝᵐ`, as `EuclideanSpace ℝ (Fin m)`. -/
public abbrev ShockState (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The shock surface `Σ`, the zero set of the level-set function `ψ` in `Ω`. -/
public def shockSurface (d : ℕ) (Ω : Set (ShockSpacetime d)) (ψ : ShockSpacetime d → ℝ) :
    Set (ShockSpacetime d) :=
  {p ∈ Ω | ψ p = 0}

/-- The region `Ω₋` on the negative side of the shock surface. -/
public def shockSideMinus (d : ℕ) (Ω : Set (ShockSpacetime d)) (ψ : ShockSpacetime d → ℝ) :
    Set (ShockSpacetime d) :=
  {p ∈ Ω | ψ p < 0}

/-- The region `Ω₊` on the positive side of the shock surface. -/
public def shockSidePlus (d : ℕ) (Ω : Set (ShockSpacetime d)) (ψ : ShockSpacetime d → ℝ) :
    Set (ShockSpacetime d) :=
  {p ∈ Ω | ψ p > 0}

/-- Spatial gradient of `ψ` at `p`, the spatial part `νₓ` of the space-time normal
(up to the common positive normalizing factor). -/
public noncomputable def shockSpatialGrad (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y => ψ (y, p.2)) p.1

/-- Time partial of `ψ` at `p`, the time part `νₜ` of the space-time normal
(up to the common positive normalizing factor). -/
public noncomputable def shockTimeDeriv (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : ℝ :=
  deriv (fun τ => ψ (p.1, τ)) p.2

/-- Spatial unit normal `𝐧 = νₓ / |νₓ|` of the shock surface at `p`. -/
public noncomputable def shockNormal (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : EuclideanSpace ℝ (Fin d) :=
  ‖shockSpatialGrad d ψ p‖⁻¹ • shockSpatialGrad d ψ p

/-- Normal shock speed `s = -νₜ / |νₓ|` at `p`. -/
public noncomputable def shockSpeed (d : ℕ) (ψ : ShockSpacetime d → ℝ)
    (p : ShockSpacetime d) : ℝ :=
  -(shockTimeDeriv d ψ p) / ‖shockSpatialGrad d ψ p‖

/-- Time partial `∂φ/∂t` of a test function at `p`. -/
public noncomputable def testTimeDeriv (d m : ℕ) (φ : ShockSpacetime d → ShockState m)
    (p : ShockSpacetime d) : ShockState m :=
  (fderiv ℝ (fun τ : ℝ => φ (p.1, τ)) p.2) 1

/-- Spatial partial `∂φ/∂xⱼ` of a test function at `p`, along the `j`-th basis vector. -/
public noncomputable def testSpaceDeriv (d m : ℕ) (φ : ShockSpacetime d → ShockState m)
    (j : Fin d) (p : ShockSpacetime d) : ShockState m :=
  (fderiv ℝ (fun h : ℝ => φ (p.1 + h • EuclideanSpace.single j (1 : ℝ), p.2)) 0) 1

/-- Weak-form integrand `𝐔·∂φ/∂t + ∑ⱼ 𝐅ⱼ(𝐔)·∂φ/∂xⱼ` at `p`. -/
public noncomputable def weakIntegrand (d m : ℕ)
    (F : ShockState m → Matrix (Fin m) (Fin d) ℝ)
    (U φ : ShockSpacetime d → ShockState m) (p : ShockSpacetime d) : ℝ :=
  (∑ i : Fin m, (U p) i * (testTimeDeriv d m φ p) i) +
    ∑ j : Fin d, ∑ i : Fin m, (F (U p)) i j * (testSpaceDeriv d m φ j p) i

/-- `i`-th component of `∂𝐔/∂t + ∑ⱼ ∂(𝐅ⱼ(𝐔))/∂xⱼ` at `p`. -/
public noncomputable def conservationResidual (d m : ℕ)
    (F : ShockState m → Matrix (Fin m) (Fin d) ℝ)
    (U : ShockSpacetime d → ShockState m) (p : ShockSpacetime d) (i : Fin m) : ℝ :=
  deriv (fun τ => (U (p.1, τ)) i) p.2 +
    ∑ j : Fin d, deriv (fun h => (F (U (p.1 + h • EuclideanSpace.single j (1 : ℝ), p.2))) i j)
      (0 : ℝ)

/-- Momentum index: `j : Fin d` sits at position `j.val + 1` in `Fin (d + 2)`. -/
public def eulerMomentumIdx (d : ℕ) (j : Fin d) : Fin (d + 2) :=
  ⟨j.val + 1, by have hj := j.isLt; omega⟩

/-- Density `ρ = U 0` of an Euler state `𝐔 = (ρ, ρ𝐮, ρE)`. -/
public noncomputable def eulerDensity (d : ℕ) (U : ShockState (d + 2)) : ℝ :=
  U ⟨0, by omega⟩

/-- Momentum component `ρuⱼ` of an Euler state. -/
public noncomputable def eulerMomentum (d : ℕ) (U : ShockState (d + 2)) (j : Fin d) : ℝ :=
  U (eulerMomentumIdx d j)

/-- Total energy density `ρE` of an Euler state. -/
public noncomputable def eulerEnergy (d : ℕ) (U : ShockState (d + 2)) : ℝ :=
  U (Fin.last (d + 1))

/-- Ideal-gas pressure `p = (γ - 1)(ρE - |m|²/(2ρ))` of an Euler state. -/
public noncomputable def eulerPressure (d : ℕ) (γ : ℝ) (U : ShockState (d + 2)) : ℝ :=
  (γ - 1) * (eulerEnergy d U - (∑ j : Fin d, (eulerMomentum d U j) ^ 2) / (2 * eulerDensity d U))

/-- Admissible Euler states: the states with positive density `ρ > 0`. -/
public def eulerStateDomain (d : ℕ) : Set (ShockState (d + 2)) :=
  {U | 0 < eulerDensity d U}

/-- Total enthalpy per unit mass `H = (ρE + p) / ρ` of an Euler state. -/
public noncomputable def eulerEnthalpy (d : ℕ) (γ : ℝ) (U : ShockState (d + 2)) : ℝ :=
  (eulerEnergy d U + eulerPressure d γ U) / eulerDensity d U

/-- Compressible Euler flux as a `(d+2) × d` matrix: mass row `ρuⱼ`, momentum rows
`(ρuₖ)(ρuⱼ)/ρ + p δₖⱼ`, energy row `H ρuⱼ`. -/
public noncomputable def eulerFlux (d : ℕ) (γ : ℝ) (U : ShockState (d + 2)) :
    Matrix (Fin (d + 2)) (Fin d) ℝ :=
  Matrix.of (fun i j =>
    if _h0 : i.val = 0 then eulerMomentum d U j
    else if _hlast : i.val = d + 1 then eulerEnthalpy d γ U * eulerMomentum d U j
    else
      let k : Fin d := ⟨i.val - 1, by have hi := i.isLt; omega⟩
      (eulerMomentum d U k * eulerMomentum d U j) / eulerDensity d U +
        eulerPressure d γ U * (if k = j then 1 else 0))

/-!
## B. Equivalence of weak conservation and the jump condition

The level is regular, so its zero set is null. A one-sided cutoff compares
each weak action with a constant transverse drift. A translated bump detects
any gap between the two normal fluxes. When they agree, local estimates at
arbitrarily small tolerance give cancellation for all compact tests.
-/

open MathlibExt.Analysis.PDE.Shock

/-- **Rankine–Hugoniot jump condition for hyperbolic systems of conservation laws.**
Let `Ω ⊆ ℝᵈ × (0, T)` (`d ≥ 1`) be open, let `𝐅 : 𝒪 → ℝᵐˣᵈ` be a `C¹` flux on an open state
domain `𝒪 ⊆ ℝᵐ`, and let the shock surface `Σ ⊂ Ω` be the zero set of a smooth (`C^∞`)
level-set function `ψ`, dividing `Ω` into the open regions `Ω₋ = {ψ < 0}` and `Ω₊ = {ψ > 0}`,
with the space-time normal oriented from `Ω₋` into `Ω₊` (the direction of `∇ψ`), spatial
normal `𝐧 = νₓ / |νₓ|` and normal shock speed `s = -νₜ / |νₓ|` with `νₓ ≠ 𝟎` on `Σ`. Suppose
`𝐔 : Ω → 𝒪` is `C¹` on each side `Ω±` and extends continuously with one-sided limits `𝐔±`
to `Σ`.

Then `𝐔` is a distributional (weak) solution of `∂𝐔/∂t + ∑ⱼ ∂(𝐅ⱼ(𝐔))/∂xⱼ = 𝟎`, i.e. the
weak integral vanishes for every test function `𝛗 ∈ C_c^∞(Ω; ℝᵐ)` (smooth, compactly
supported, with closed support `tsupport 𝛗 ⊆ Ω`), if and only if `𝐔` satisfies the PDE
classically on `Ω₋ ∪ Ω₊` and the Rankine–Hugoniot jump condition
`s(𝐔₊ - 𝐔₋) = (𝐅(𝐔₊) - 𝐅(𝐔₋))·𝐧` holds at every point of `Σ`.

The one-sided traces are required to take values in `𝒪` on `Σ`, implicit in the page's
conclusion where `𝐅(𝐔±)` is evaluated. The flux is `C¹` entrywise, which for finite `m × d`
is the page's `C¹` flux. The level-set description of `Σ` with nonvanishing spatial gradient
encodes the page's smooth oriented hypersurface with `νₓ ≠ 𝟎`.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS Graduate Studies in
Mathematics 19, 2010), Section 3.4.1, Theorem 1, <https://bookstore.ams.org/gsm-19-r>;
C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed. (Springer,
2016), Section 3.1, <https://doi.org/10.1007/978-3-662-49451-6>. -/
public theorem rankine_hugoniot_jump_condition
    (d m : ℕ) (_hd : 1 ≤ d)
    (T : ℝ)
    (Ω : Set (ShockSpacetime d)) (hΩ : IsOpen Ω)
    (_hΩT : Ω ⊆ univ ×ˢ Ioo 0 T)
    (O : Set (ShockState m)) (_hO : IsOpen O)
    (F : ShockState m → Matrix (Fin m) (Fin d) ℝ)
    (hF : ∀ i : Fin m, ∀ j : Fin d, ContDiffOn ℝ 1 (fun u => (F u) i j) O)
    (ψ : ShockSpacetime d → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hspatial : ∀ p ∈ shockSurface d Ω ψ, shockSpatialGrad d ψ p ≠ 0)
    (U : ShockSpacetime d → ShockState m)
    (hUrange : ∀ p ∈ Ω, U p ∈ O)
    (hUleft : ContDiffOn ℝ 1 U (shockSideMinus d Ω ψ))
    (hUright : ContDiffOn ℝ 1 U (shockSidePlus d Ω ψ))
    (Uminus Uplus : ShockSpacetime d → ShockState m)
    (hUminusCont : ContinuousOn Uminus (shockSideMinus d Ω ψ ∪ shockSurface d Ω ψ))
    (hUplusCont : ContinuousOn Uplus (shockSidePlus d Ω ψ ∪ shockSurface d Ω ψ))
    (hUminusEq : ∀ p ∈ shockSideMinus d Ω ψ, Uminus p = U p)
    (hUplusEq : ∀ p ∈ shockSidePlus d Ω ψ, Uplus p = U p)
    (hUminusRange : ∀ p ∈ shockSurface d Ω ψ, Uminus p ∈ O)
    (hUplusRange : ∀ p ∈ shockSurface d Ω ψ, Uplus p ∈ O) :
    (∀ (φ : ShockSpacetime d → ShockState m),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ p in Ω, weakIntegrand d m F U φ p = 0)
    ↔
    ((∀ p ∈ shockSideMinus d Ω ψ ∪ shockSidePlus d Ω ψ, ∀ i : Fin m,
        conservationResidual d m F U p i = 0)
      ∧
      (∀ p ∈ shockSurface d Ω ψ, ∀ i : Fin m,
        shockSpeed d ψ p * ((Uplus p) i - (Uminus p) i)
          = ∑ j : Fin d, ((F (Uplus p)) i j - (F (Uminus p)) i j) *
            (shockNormal d ψ p) j)) := by
  let : (MeasureTheory.volume : MeasureTheory.Measure (Space d)).IsAddHaarMeasure := volume_haar d
  have hm : shockSideMinus d Ω ψ = side Ω (-ψ) := by
    ext x
    simp [shockSideMinus, side]
  have hp : shockSidePlus d Ω ψ = side Ω ψ := rfl
  have hs : shockSurface d Ω ψ = surface Ω ψ := rfl
  rw [hm] at hUleft hUminusCont hUminusEq
  rw [hp] at hUright hUplusCont hUplusEq
  have hminus : ContinuousOn Uminus (closedSide Ω (-ψ)) := by
    rw [closedSide_eq, surface_neg]
    exact hUminusCont
  have hplus : ContinuousOn Uplus (closedSide Ω ψ) := by
    rw [closedSide_eq]
    exact hUplusCont
  have hrminus : MapsTo Uminus (surface Ω (-ψ)) O := by
    rw [surface_neg]
    exact fun x hx => hUminusRange x hx
  have hrplus : MapsTo Uplus (surface Ω ψ) O := fun x hx => hUplusRange x hx
  have hr : MapsTo U Ω O := fun x hx => hUrange x hx
  have hdata (i : Fin m) :
      Data Ω ψ (axes d) (row F U i) (row F Uplus i) (row F Uminus i) :=
    row_data hΩ hψ hspatial (row_trace hF hr hUright hplus hUplusEq hrplus i)
      (row_trace hF hr hUleft hminus hUminusEq hrminus i)
  have pairing (φ : ShockSpacetime d → ShockState m) (hφ : ContDiff ℝ ∞ φ) :
      weakIntegrand d m F U φ = paired F U φ := by
    funext x
    exact (paired_eq hφ F U x).symm
  have hw : (∀ φ : ShockSpacetime d → ShockState m,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ p in Ω, weakIntegrand d m F U φ p = 0) ↔ ∀ i, Weak Ω (axes d) (row F U i) := by
    rw [← vector_iff hdata]
    constructor
    · intro h φ hd hc ht
      rw [← pairing φ hd]
      exact h φ hd hc ht
    · intro h φ hd hc ht
      rw [pairing φ hd]
      exact h φ hd hc ht
  have residual (x : Space d) (hx : x ∈ side Ω (-ψ) ∪ side Ω ψ) (i : Fin m) :
      conservationResidual d m F U x i = divergence (axes d) (row F U i) x := by
    symm
    apply row_residual
    intro k
    rcases hx with h | h
    · exact (((hdata i).neg.smooth k).contDiffAt
        ((side_open hΩ hψ.continuousOn.neg).mem_nhds h)).differentiableAt one_ne_zero
    · exact (((hdata i).pos.smooth k).contDiffAt
        ((side_open hΩ hψ.continuousOn).mem_nhds h)).differentiableAt one_ne_zero
  have jump (x : Space d) (hx : x ∈ surface Ω ψ) (i : Fin m) :
      transport (axes d) (row F Uplus i) ψ x = transport (axes d) (row F Uminus i) ψ x ↔
        shockSpeed d ψ x * (Uplus x i - Uminus x i) =
          ∑ j, (F (Uplus x) i j - F (Uminus x) i j) * shockNormal d ψ x j :=
    row_jump ((hψ.contDiffAt (hΩ.mem_nhds hx.1)).differentiableAt (by simp))
      (hspatial x hx) F Uplus Uminus i
  rw [hw, hm, hp, hs]
  constructor
  · intro h
    have hi (i : Fin m) := (hdata i).weak_iff.mp (h i)
    exact ⟨fun x hx i => (residual x hx i).trans ((hi i).1 x hx),
      fun x hx i => (jump x hx i).mp ((hi i).2 x hx)⟩
  · rintro ⟨hbulk, hjump⟩ i
    exact (hdata i).weak_iff.mpr ⟨fun x hx => (residual x hx i).symm.trans (hbulk x hx i),
      fun x hx => (jump x hx i).mpr (hjump x hx i)⟩

end WantedExt.Physics
