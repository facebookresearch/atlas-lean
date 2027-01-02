/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Physlib.Mathematics.Calculus.Divergence

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearized acoustics: wave equation, Helmholtz equation and plane waves

## i. Overview

A uniform inviscid fluid at rest, with density `ρ₀`, pressure `p₀` and sound speed `c₀`, is
perturbed by small density, pressure and velocity fields `ρ'`, `p'`, `u'` on an open set `Ω ⊆ ℝ³`,
with a volumetric mass injection `q_m` and a body-force density `f_v`. The linearized equations are
`∂ρ'/∂t + ρ₀ ∇·u' = q_m`, `ρ₀ ∂u'/∂t + ∇p' = f_v` and `p' = c₀² ρ'`.

This file proves, with classical derivatives throughout, that

- the linearized equations give the acoustic wave equation
  `(1/c₀²) ∂²p'/∂t² − Δp' = ∂q_m/∂t − ∇·f_v` (`Acoustics.wave_equation_of_linearized_acoustics`),
  the time derivative and the divergence being interchanged by the symmetry of second derivatives;
- for fields `Re (ĥ e^{-iωt})` of constant frequency `ω > 0` the wave equation is the Helmholtz
  equation `Δp + k² p = −g`, `k = ω / c₀`, `g = −iω q̂ − ∇·f̂`
  (`Acoustics.helmholtz_of_wave_equation`);
- a source-free plane wave `p = p_a e^{i k n·x}` of a unit direction `n` solves `Δp + k² p = 0`
  (`Acoustics.planeWave_helmholtz`) and, for `ω > 0` and `k = ω / c₀`, has the particle velocity
  `û = p n / (ρ₀ c₀)` determined by the linearized momentum equation
  (`Acoustics.plane_wave_velocity`), the characteristic impedance `Z₀ = ρ₀ c₀ > 0`
  (`Acoustics.plane_wave_impedance`) and the time-averaged intensity `|p_a|² / (2 ρ₀ c₀)` in the
  direction `n` (`Acoustics.plane_wave_intensity`).

The derivatives are never taken from `deriv` or `fderiv` alone. The wave theorem assumes that the
three perturbations `ρ'`, `p'`, `u'` are jointly `C²` on `Ω × ℝ`. The Helmholtz theorem assumes that
the pressure amplitude is `C²` and the force components are differentiable on `Ω`; it needs no
spatial regularity of the injection. This makes every derivative in the statements an actual
derivative. The gradient and the Laplacian are Mathlib's `gradient` and `Laplacian.laplacian`; the
divergence is Physlib's `divergence ℝ`, the trace of the Fréchet derivative. The speed of sound
enters through the first-order state relation `p' = c₀² ρ'`, an input of the linearization.

## ii. Key results

- `Acoustics.wave_equation_of_linearized_acoustics`: the wave equation with sources.
- `Acoustics.helmholtz_of_wave_equation`: the Helmholtz equation for constant-frequency fields.
- `Acoustics.planeWave_helmholtz`: a plane wave of unit direction is source-free.
- `Acoustics.plane_wave_velocity`: the particle velocity of a source-free plane wave.
- `Acoustics.plane_wave_impedance`, `Acoustics.plane_wave_intensity`: the impedance and the
  intensity.

## iii. Table of contents

- A. The fluid and the operators
- B. Derivatives in position and time
- C. The wave equation
- D. Constant-frequency fields and the Helmholtz equation
- E. Plane waves, impedance and intensity

## iv. References

- [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications* (§§1-5 to
  1-8 and §1-11, pp. 15–42)][pierce1981acoustics]
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace Acoustics

/-! ## A. The fluid and the operators -/

-- Three-dimensional Euclidean space, the physical space of the fluid.
local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- A uniform inviscid fluid at rest and its isentropic pressure–density relation.

The fluid has density `ρ₀ > 0`, pressure `p₀ > 0` and no velocity. `pressureOfDensity` is the
pressure as a function of the density along the isentrope through the rest state, so
`pressureOfDensity ρ₀ = p₀`, and its derivative at `ρ₀` is `c₀ ^ 2`: `c₀ > 0` is the adiabatic
sound speed `√((∂p/∂ρ)_s)` at rest. The theorems below use `ρ₀` and `c₀` only; the first-order
state relation `p' = c₀² ρ'` is a hypothesis of the theorems, not derived from
`pressureOfDensity`, and the rest pressure `p₀` plays no role in the conclusions, since the
linearized equations contain only the perturbations.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-5, Eqs. (1-5.2c′), (1-5.3c), p. 16)][pierce1981acoustics]. -/
structure QuiescentFluid where
  /-- The density at rest. -/
  ρ₀ : ℝ
  /-- The pressure at rest. -/
  p₀ : ℝ
  /-- The adiabatic sound speed. -/
  c₀ : ℝ
  /-- The pressure as a function of the density along the isentrope through the rest state. -/
  pressureOfDensity : ℝ → ℝ
  /-- The density at rest is positive. -/
  ρ₀_pos : 0 < ρ₀
  /-- The pressure at rest is positive. -/
  p₀_pos : 0 < p₀
  /-- The sound speed is positive. -/
  c₀_pos : 0 < c₀
  /-- The isentrope passes through the rest state. -/
  pressure_ρ₀ : pressureOfDensity ρ₀ = p₀
  /-- The squared sound speed is the derivative of the pressure with respect to the density. -/
  hasDerivAt_pressure : HasDerivAt pressureOfDensity (c₀ ^ 2) ρ₀

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma slice_fderiv {F : Space3 × ℝ → V} {x : Space3} {t : ℝ} (hF : DifferentiableAt ℝ F (x,
    t)) (v : Space3) :
    fderiv ℝ (fun y => F (y, t)) x v = fderiv ℝ F (x, t) (v, 0) := by
  have hF' : HasFDerivAt F (fderiv ℝ F (x, t)) ((fun e : Space3 => (e, t)) x) := hF.hasFDerivAt
  have h := hF'.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have h2 : fderiv ℝ (fun y => F (y, t)) x = (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ
      Space3 ℝ) :=
    h.fderiv
  rw [h2]; simp

private lemma time_hasDeriv {F : Space3 × ℝ → V} {x : Space3} {t : ℝ} (hF : DifferentiableAt ℝ F
    (x, t)) :
    HasDerivAt (fun s => F (x, s)) (fderiv ℝ F (x, t) (0, 1)) t := by
  have hF' : HasFDerivAt F (fderiv ℝ F (x, t)) ((fun s : ℝ => (x, s)) t) := hF.hasFDerivAt
  have h := (hF'.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).hasDerivAt
  exact h.congr_deriv (by simp)

private lemma diffAt_of_contDiffOn {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) :
    DifferentiableAt ℝ F (x, t) :=
  ((hF.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩)).differentiableAt (by norm_num))

private lemma diffAt_fderiv {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) :
    DifferentiableAt ℝ (fderiv ℝ F) (x, t) := by
  have h := hF.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds
    (show (x, t) ∈ Ω ×ˢ univ from ⟨hx, mem_univ t⟩))
  exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- The time derivative of the spatial derivative. -/
private lemma time_deriv_space_fderiv {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) (v : Space3) :
    HasDerivAt (fun s => fderiv ℝ (fun y => F (y, s)) x v)
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (v, 0)) t := by
  have hD := diffAt_fderiv hΩ hF hx t
  have hD' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) ((fun s : ℝ => (x, s)) t) :=
    hD.hasFDerivAt
  have h1 := (hD'.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).hasDerivAt
  have h2 := ((ContinuousLinearMap.apply ℝ V ((v, (0 : ℝ)) : Space3 ×
      ℝ)).hasFDerivAt.comp_hasDerivAt t h1)
  have h3 : (fun s => fderiv ℝ (fun y => F (y, s)) x v) = fun s => fderiv ℝ F (x, s) (v, 0) := by
    funext s; exact slice_fderiv (diffAt_of_contDiffOn hΩ hF hx s) v
  rw [h3]
  exact h2.congr_deriv (by simp)

/-- The spatial derivative of the time derivative. -/
private lemma space_fderiv_time_deriv {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) (v : Space3) :
    fderiv ℝ (fun y => deriv (fun s => F (y, s)) t) x v =
      fderiv ℝ (fderiv ℝ F) (x, t) (v, 0) (0, 1) := by
  have hD := diffAt_fderiv hΩ hF hx t
  have hD' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) ((fun e : Space3 => (e, t)) x)
      :=
    hD.hasFDerivAt
  have h1 := hD'.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have h2 := ((ContinuousLinearMap.apply ℝ V ((0, (1 : ℝ)) : Space3 × ℝ)).hasFDerivAt.comp x h1)
  have h3 : (fun y => deriv (fun s => F (y, s)) t) =ᶠ[𝓝 x] fun y => fderiv ℝ F (y, t) (0, 1) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (time_hasDeriv (diffAt_of_contDiffOn hΩ hF hy t)).deriv
  rw [h3.fderiv_eq]
  have h4 : fderiv ℝ (fun y => fderiv ℝ F (y, t) (0, 1)) x =
      (ContinuousLinearMap.apply ℝ V ((0, (1 : ℝ)) : Space3 × ℝ)).comp
        ((fderiv ℝ (fderiv ℝ F) (x, t)).comp (ContinuousLinearMap.inl ℝ Space3 ℝ)) := h2.fderiv
  rw [h4]
  simp


/-- For `u` Fréchet differentiable at `x`, the divergence of the vector field `u` on `Space3` in
Physlib's `divergence ℝ`, the trace of the Fréchet derivative, is `∑ i, ∂uᵢ/∂xᵢ`: the `i`-th
component of the derivative in the `i`-th coordinate direction. The displayed Lean identity uses
the totalized `fderiv` on both sides otherwise. -/
private lemma divergence_eq_sum (u : Space3 → Space3) (x : Space3) :
    divergence ℝ u x = ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i := by
  have h := congrFun (divergence_eq_sum_fderiv' (𝕜 := ℝ) (E := Space3)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (f := u)) x
  simpa using h

private lemma gradient_apply (f : Space3 → ℝ) (y : Space3) (i : Fin 3) :
    gradient f y i = fderiv ℝ f y (EuclideanSpace.single i 1) := by
  have h := congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ)))
    (toDual_gradient (𝕜 := ℝ) (f := f) (x := y))
  simp only [InnerProductSpace.toDual_apply_apply] at h
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h

private lemma divergence_gradient {f : Space3 → ℝ} {x : Space3} (hf : ContDiffAt ℝ 2 f x) :
    divergence ℝ (gradient f) x = Laplacian.laplacian f x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (gradient f) x :=
    ((InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.differentiableAt).comp x hD
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun
      (Fin 3) ℝ)]
  simp only [divergence_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (fun y => gradient f y i) x (EuclideanSpace.single i 1) =
      fderiv ℝ (gradient f) x (EuclideanSpace.single i 1) i := by
    have e : fderiv ℝ (fun y => gradient f y i) x =
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (fderiv ℝ (gradient f) x) :=
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
    rw [e]; rfl
  rw [← h1]
  have h2 : (fun y => gradient f y i) = fun y => fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y => gradient_apply f y i
  rw [h2, fderiv_clm_apply hD (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]


private lemma time_hasDeriv_fderiv {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) (w : Space3 × ℝ) :
    HasDerivAt (fun s => fderiv ℝ F (x, s) w)
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) w) t := by
  have hD := diffAt_fderiv hΩ hF hx t
  have hD' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) ((fun s : ℝ => (x, s)) t) :=
    hD.hasFDerivAt
  have h1 := (hD'.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).hasDerivAt
  have h2 := ((ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp_hasDerivAt t h1)
  exact h2.congr_deriv (by simp)

private lemma hasFDerivAt_timeDeriv {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) :
    HasFDerivAt (fun y => deriv (fun s => F (y, s)) t)
      ((ContinuousLinearMap.apply ℝ V ((0, (1 : ℝ)) : Space3 × ℝ)).comp
        ((fderiv ℝ (fderiv ℝ F) (x, t)).comp (ContinuousLinearMap.inl ℝ Space3 ℝ))) x := by
  have hD := diffAt_fderiv hΩ hF hx t
  have hD' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) ((fun e : Space3 => (e, t)) x)
      :=
    hD.hasFDerivAt
  have h1 := hD'.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have h2 := ((ContinuousLinearMap.apply ℝ V ((0, (1 : ℝ)) : Space3 × ℝ)).hasFDerivAt.comp x h1)
  have h3 : (fun y => deriv (fun s => F (y, s)) t) =ᶠ[𝓝 x] fun y => fderiv ℝ F (y, t) (0, 1) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (time_hasDeriv (diffAt_of_contDiffOn hΩ hF hy t)).deriv
  exact h2.congr_of_eventuallyEq h3

private lemma hasDerivAt_divergence_slice {U : Space3 × ℝ → Space3} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hU : ContDiffOn ℝ 2 U (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) :
    HasDerivAt (fun s => divergence ℝ (fun y => U (y, s)) x)
      (∑ i, fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (EuclideanSpace.single i 1, 0) i) t := by
  simp only [divergence_eq_sum]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
  exact ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (time_deriv_space_fderiv hΩ hU hx t (EuclideanSpace.single i 1)))

private lemma divergence_timeDeriv {U : Space3 × ℝ → Space3} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hU : ContDiffOn ℝ 2 U (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) :
    divergence ℝ (fun y => deriv (fun s => U (y, s)) t) x =
      ∑ i, fderiv ℝ (fderiv ℝ U) (x, t) (EuclideanSpace.single i 1, 0) (0, 1) i := by
  simp only [divergence_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [space_fderiv_time_deriv hΩ hU hx t]

private lemma contDiffAt_slice {F : Space3 × ℝ → V} {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ univ)) {x : Space3} (hx : x ∈ Ω) (t : ℝ) :
    ContDiffAt ℝ 2 (fun y => F (y, t)) x := by
  have h := hF.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds
    (show (x, t) ∈ Ω ×ˢ univ from ⟨hx, mem_univ t⟩))
  exact h.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- **The linearized acoustic equations give the acoustic wave equation.** Let `F` be a quiescent
fluid and `Ω ⊆ ℝ³` open. Let the density, pressure and velocity perturbations `ρ'`, `p'`, `u'`
be `C²` in position and time on `Ω × ℝ`, and let `q_m` (a volumetric mass injection) and `f_v`
(a body-force density) be the sources for which, at every position of `Ω` and every time,
`∂ρ'/∂t + ρ₀ ∇·u' = q_m`, `ρ₀ ∂u'/∂t + ∇p' = f_v` and `p' = c₀² ρ'`. Then at every position of
`Ω` and every time `t`, `q_m` is differentiable in `t`, `f_v` is differentiable in position, and
`(1/c₀²) ∂²p'/∂t² − Δp' = ∂q_m/∂t − ∇·f_v`.

The regularity is the classical one: the three fields have continuous derivatives of order two
in position and time, so that the mixed derivatives `∂_t ∇·u'` and `∇·∂_t u'` agree. This is
proved here, from the symmetry of the second Fréchet derivative at each point, not assumed. The
sources need no hypothesis, since the equations determine them from the fields. The relation
`p' = c₀² ρ'` is the first-order state relation of the linearization, an input; it is not
derived from `QuiescentFluid.pressureOfDensity`.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-5, Eqs. (1-5.3a–c), p. 16; §1-6, Eq. (1-6.1), p. 18)][pierce1981acoustics]. The book treats
the source-free case and eliminates the fields by interchanging the time derivative and the
divergence. The mass-injection and body-force sources, the right-hand side `∂q_m/∂t − ∇·f_v` and
the regularity are derived here. -/
theorem wave_equation_of_linearized_acoustics (F : QuiescentFluid) {Ω : Set Space3} (hΩ : IsOpen Ω)
    {ρ' p' : Space3 → ℝ → ℝ} {u' fv : Space3 → ℝ → Space3} {qm : Space3 → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 (fun z : Space3 × ℝ => ρ' z.1 z.2) (Ω ×ˢ univ))
    (hp : ContDiffOn ℝ 2 (fun z : Space3 × ℝ => p' z.1 z.2) (Ω ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun z : Space3 × ℝ => u' z.1 z.2) (Ω ×ˢ univ))
    (h1 : ∀ x ∈ Ω, ∀ t,
      deriv (fun s => ρ' x s) t + F.ρ₀ * divergence ℝ (fun y => u' y t) x = qm x t)
    (h2 : ∀ x ∈ Ω, ∀ t, F.ρ₀ • deriv (fun s => u' x s) t + gradient (fun y => p' y t) x = fv x t)
    (h3 : ∀ x ∈ Ω, ∀ t, p' x t = F.c₀ ^ 2 * ρ' x t) :
    ∀ x ∈ Ω, ∀ t,
      DifferentiableAt ℝ (fun s => qm x s) t ∧ DifferentiableAt ℝ (fun y => fv y t) x ∧
      (1 / F.c₀ ^ 2) * deriv (fun s => deriv (fun r => p' x r) s) t -
          Laplacian.laplacian (fun y => p' y t) x =
        deriv (fun s => qm x s) t - divergence ℝ (fun y => fv y t) x := by
  set c0 := F.c₀ with hc0def
  set ρ0 := F.ρ₀ with hρ0def
  have hc0 : 0 < c0 := F.c₀_pos
  have hρ0 : 0 < ρ0 := F.ρ₀_pos
  intro x hx t
  have hdR := fun s => diffAt_of_contDiffOn hΩ hρ hx s
  -- the second time derivative of the density perturbation
  have hR1 : ∀ s, deriv (fun r => ρ' x r) s =
      fderiv ℝ (fun z : Space3 × ℝ => ρ' z.1 z.2) (x, s) (0, 1) := fun s => (time_hasDeriv (hdR
          s)).deriv
  have hR2 : HasDerivAt (fun s => deriv (fun r => ρ' x r) s)
      (fderiv ℝ (fderiv ℝ (fun z : Space3 × ℝ => ρ' z.1 z.2)) (x, t) (0, 1) (0, 1)) t := by
    have h := time_hasDeriv_fderiv hΩ hρ hx t (0, 1)
    exact (funext hR1 ▸ h)
  -- the continuity equation, differentiated in time
  have hB := hasDerivAt_divergence_slice hΩ hu hx t
  have hq : HasDerivAt (fun s => qm x s)
      (fderiv ℝ (fderiv ℝ (fun z : Space3 × ℝ => ρ' z.1 z.2)) (x, t) (0, 1) (0, 1) +
        ρ0 * ∑ i, fderiv ℝ (fderiv ℝ (fun z : Space3 × ℝ => u' z.1 z.2)) (x, t) (0, 1)
          (EuclideanSpace.single i 1, 0) i) t := by
    have := hR2.add (hB.const_mul ρ0)
    convert this using 1
    funext s
    exact (h1 x hx s).symm
  -- the momentum equation, in the divergence
  have hUt := hasFDerivAt_timeDeriv hΩ hu hx t
  have hpslice := contDiffAt_slice hΩ hp hx t
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun y => p' y t)) x :=
    (hpslice.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgrad : DifferentiableAt ℝ (gradient (fun y => p' y t)) x :=
    ((InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv.differentiableAt).comp x hD
  have hev : (fun y => fv y t) =ᶠ[𝓝 x] fun y =>
      ρ0 • deriv (fun s => u' y s) t + gradient (fun y => p' y t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (h2 y hy t).symm
  have hdiff : DifferentiableAt ℝ (fun y => ρ0 • deriv (fun s => u' y s) t + gradient (fun y => p'
      y t) y) x :=
    (hUt.differentiableAt.const_smul ρ0).add hgrad
  have hdiv : divergence ℝ (fun y => fv y t) x =
      ρ0 * divergence ℝ (fun y => deriv (fun s => u' y s) t) x +
        divergence ℝ (gradient (fun y => p' y t)) x := by
    simp only [divergence_eq_sum]
    have hWd : DifferentiableAt ℝ (fun y => deriv (fun s => u' y s) t) x := hUt.differentiableAt
    have key : fderiv ℝ (fun y => ρ0 • deriv (fun s => u' y s) t + gradient (fun y => p' y t) y) x =
        ρ0 • fderiv ℝ (fun y => deriv (fun s => u' y s) t) x +
          fderiv ℝ (gradient (fun y => p' y t)) x :=
      ((hWd.hasFDerivAt.const_smul ρ0).add hgrad.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, key]
    simp [Finset.mul_sum, Finset.sum_add_distrib]
  rw [divergence_gradient hpslice, divergence_timeDeriv hΩ hu hx t] at hdiv
  -- symmetry of the second derivative
  have hsymm := ((hu.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds
    (show (x, t) ∈ Ω ×ˢ univ from ⟨hx, mem_univ t⟩))).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]))
  have hsum : ∑ i, fderiv ℝ (fderiv ℝ (fun z : Space3 × ℝ => u' z.1 z.2)) (x, t)
        (EuclideanSpace.single i 1, 0) (0, 1) i =
      ∑ i, fderiv ℝ (fderiv ℝ (fun z : Space3 × ℝ => u' z.1 z.2)) (x, t) (0, 1)
        (EuclideanSpace.single i 1, 0) i :=
    Finset.sum_congr rfl fun i _ => by rw [hsymm]
  -- the second time derivative of the pressure perturbation
  have hP2 : HasDerivAt (fun s => deriv (fun r => p' x r) s)
      (c0 ^ 2 * fderiv ℝ (fderiv ℝ (fun z : Space3 × ℝ => ρ' z.1 z.2)) (x, t) (0, 1) (0, 1)) t := by
    have h := hR2.const_mul (c0 ^ 2)
    convert h using 1
    funext s
    have : (fun r => p' x r) = fun r => c0 ^ 2 * ρ' x r := funext fun r => h3 x hx r
    rw [this]
    exact deriv_const_mul _ (time_hasDeriv (hdR s)).differentiableAt
  refine ⟨hq.differentiableAt, hdiff.congr_of_eventuallyEq hev, ?_⟩
  rw [hP2.deriv, hq.deriv, hdiv, hsum]
  field_simp
  ring

/-! ## Harmonic phasors -/

/-- The time factor `e^{-iωt}` of a constant-frequency field.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-8, Eq. (1-8.1), p. 25; the factor `e^{-iωt}` rather than `e^{+iωt}` is the one of p.
26)][pierce1981acoustics]. -/
noncomputable def phase (ω t : ℝ) : ℂ := Complex.exp (-(Complex.I * ω * t))

private lemma hasDerivAt_phase (ω t : ℝ) :
    HasDerivAt (phase ω) (-(Complex.I * ω) * phase ω t) t := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun r : ℝ => -(Complex.I * ω * (r : ℂ))) (-(Complex.I * ω)) t := by
    have := (h1.const_mul (Complex.I * ω)).neg
    convert this using 1
    simp
  have h3 := h2.cexp
  exact h3.congr_deriv (by simp only [phase]; ring)

private lemma hasDerivAt_re_phasor (a : ℂ) (ω t : ℝ) :
    HasDerivAt (fun r => (a * phase ω r).re) ((a * (-(Complex.I * ω) * phase ω t)).re) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_phase ω t).const_mul a)

private lemma deriv_re_phasor (a : ℂ) (ω t : ℝ) :
    deriv (fun r => (a * phase ω r).re) t = ((a * (-(Complex.I * ω))) * phase ω t).re := by
  rw [(hasDerivAt_re_phasor a ω t).deriv]; ring_nf

private lemma deriv_deriv_re_phasor (a : ℂ) (ω t : ℝ) :
    deriv (fun s => deriv (fun r => (a * phase ω r).re) s) t =
      (-(ω : ℂ) ^ 2 * a * phase ω t).re := by
  have h : (fun s => deriv (fun r => (a * phase ω r).re) s) =
      fun s => ((a * (-(Complex.I * ω))) * phase ω s).re :=
    funext fun s => deriv_re_phasor a ω s
  rw [h, deriv_re_phasor]
  congr 1
  ring_nf
  simp [Complex.I_sq]

/-- The real-linear map `z ↦ Re (z * c)`. -/
private noncomputable def reMul (c : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip c)

@[simp] private lemma reMul_apply (c z : ℂ) : reMul c z = (z * c).re := by simp [reMul]; ring

private lemma laplacian_re_mul {p : Space3 → ℂ} {x : Space3} (hp : ContDiffAt ℝ 2 p x) (c : ℂ) :
    Laplacian.laplacian (fun y => (p y * c).re) x = (Laplacian.laplacian p x * c).re := by
  have := hp.laplacian_CLM_comp_left (l := reMul c)
  simpa [Function.comp_def] using this

/-- The divergence `∑ i, ∂fᵢ/∂xᵢ` of a complex vector field, given by its three complex components.
The derivatives are the real Fréchet derivatives of the components, `0` by convention where a
component is not differentiable. -/
noncomputable def divergenceC (f : Fin 3 → Space3 → ℂ) (x : Space3) : ℂ :=
  ∑ i, fderiv ℝ (f i) x (EuclideanSpace.single i 1)

/-- The real vector field `Re (f e^{-iωt})`, taken componentwise, of the complex amplitude `f`. -/
noncomputable def harmonicVec (ω : ℝ) (f : Fin 3 → Space3 → ℂ) (t : ℝ) (y : Space3) : Space3 :=
  WithLp.toLp 2 fun i => (f i y * phase ω t).re

private lemma divergence_harmonicVec {f : Fin 3 → Space3 → ℂ} {x : Space3} (hf : ∀ i,
    DifferentiableAt ℝ (f i) x)
    (ω t : ℝ) :
    divergence ℝ (harmonicVec ω f t) x = (divergenceC f x * phase ω t).re := by
  have hF : DifferentiableAt ℝ (harmonicVec ω f t) x := by
    rw [differentiableAt_euclidean]
    intro i
    exact (reMul (phase ω t)).differentiableAt.comp x (hf i)
  simp only [divergence_eq_sum]
  unfold divergenceC
  have hcomp : ∀ i v, fderiv ℝ (harmonicVec ω f t) x v i =
      reMul (phase ω t) (fderiv ℝ (f i) x v) := by
    intro i v
    have e1 : fderiv ℝ (fun y => harmonicVec ω f t y i) x =
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (fderiv ℝ (harmonicVec ω f t) x) :=
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
    have e2 : fderiv ℝ (fun y => harmonicVec ω f t y i) x =
        (reMul (phase ω t)).comp (fderiv ℝ (f i) x) :=
      ((reMul (phase ω t)).hasFDerivAt.comp x (hf i).hasFDerivAt).fderiv
    have := congrArg (fun L => L v) (e1.symm.trans e2)
    simpa using this
  simp only [hcomp, reMul_apply, Complex.re_sum, Finset.sum_mul]

private lemma phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

private lemma phase_quarter {ω : ℝ} (hω : ω ≠ 0) : phase ω (Real.pi / (2 * ω)) = -Complex.I := by
  unfold phase
  have h : -(Complex.I * ω * ((Real.pi / (2 * ω) : ℝ) : ℂ)) = (-((Real.pi / 2 : ℝ) : ℂ)) *
      Complex.I := by
    have : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    push_cast
    field_simp
  rw [h, Complex.exp_mul_I]
  simp

private lemma eq_zero_of_re_phase {ω : ℝ} (hω : ω ≠ 0) {Z : ℂ} (h : ∀ t, (Z * phase ω t).re = 0) :
    Z = 0 := by
  have h0 := h 0
  have h1 := h (Real.pi / (2 * ω))
  rw [phase_zero] at h0
  rw [phase_quarter hω] at h1
  apply Complex.ext <;> simp_all

/-- **The time-harmonic wave equation is the Helmholtz equation.** Let `F` be a quiescent fluid,
`ω > 0` and `Ω ⊆ ℝ³` open. Let `p` be a complex pressure amplitude, `C²` on `Ω`, let `q` be the
amplitude of the mass injection and `f` (three complex components, differentiable on `Ω`) the
amplitude of the body force. Suppose the real fields `Re (p e^{-iωt})`, `Re (q e^{-iωt})`,
`Re (f e^{-iωt})` satisfy the acoustic wave equation `(1/c₀²) ∂²p'/∂t² − Δp' = ∂q_m/∂t − ∇·f_v`
at every position of `Ω` and every time. Then `Δp + k² p = −g` on `Ω`, where `k = ω / c₀` and
`g = −iω q − ∇·f`.

The proof takes the real part of the equation at the times `0` and `π / (2ω)`, where `e^{-iωt}`
is `1` and `−i`, as the book does for the mass-conservation equation.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-8, Eqs. (1-8.1), (1-8.11)–(1-8.13), pp. 25, 28)][pierce1981acoustics]. The book gives the
source-free equation `Δp + k² p = 0`; the source term `g` is derived here from the wave equation
with sources. -/
theorem helmholtz_of_wave_equation (F : QuiescentFluid) {ω : ℝ} (hω : 0 < ω) {Ω : Set Space3}
    (hΩ : IsOpen Ω) {p q : Space3 → ℂ} {f : Fin 3 → Space3 → ℂ}
    (hp : ContDiffOn ℝ 2 p Ω) (hf : ∀ i, DifferentiableOn ℝ (f i) Ω)
    (hwave : ∀ x ∈ Ω, ∀ t,
      (1 / F.c₀ ^ 2) * deriv (fun s => deriv (fun r => (p x * phase ω r).re) s) t -
          Laplacian.laplacian (fun y => (p y * phase ω t).re) x =
        deriv (fun s => (q x * phase ω s).re) t - divergence ℝ (harmonicVec ω f t) x) :
    ∀ x ∈ Ω, Laplacian.laplacian p x + ((ω / F.c₀ : ℝ) : ℂ) ^ 2 * p x =
      -(-(Complex.I * ω) * q x - divergenceC f x) := by
  set c0 := F.c₀ with hc0def
  set ρ0 := F.ρ₀ with hρ0def
  have hc0 : 0 < c0 := F.c₀_pos
  have hρ0 : 0 < ρ0 := F.ρ₀_pos
  intro x hx
  have hpx : ContDiffAt ℝ 2 p x := hp.contDiffAt (hΩ.mem_nhds hx)
  have hfx : ∀ i, DifferentiableAt ℝ (f i) x := fun i => (hf i).differentiableAt (hΩ.mem_nhds hx)
  have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hZ : (((1 / c0 ^ 2 : ℝ) : ℂ) * (-(ω : ℂ) ^ 2 * p x) - Laplacian.laplacian p x -
      (q x * (-(Complex.I * ω))) + divergenceC f x) = 0 := by
    apply eq_zero_of_re_phase hω.ne'
    intro t
    have h := hwave x hx t
    rw [deriv_deriv_re_phasor, laplacian_re_mul hpx, deriv_re_phasor,
      divergence_harmonicVec hfx] at h
    simp only [add_mul, sub_mul, Complex.add_re, Complex.sub_re, mul_assoc,
      Complex.re_ofReal_mul]
    simp only [mul_assoc] at h
    linarith
  have hk : ((ω / c0 : ℝ) : ℂ) ^ 2 = ((1 / c0 ^ 2 : ℝ) : ℂ) * (ω : ℂ) ^ 2 := by
    have : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    push_cast
    field_simp
  rw [hk]
  linear_combination (-1 : ℂ) * hZ

/-! ## Plane waves -/

/-- The complex amplitude `p_a e^{i k n·x}` of a plane wave with amplitude `p_a`, wavenumber `k` and
direction `n`.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-8, Eq. (1-8.14), p. 28)][pierce1981acoustics]. -/
noncomputable def planeWave (pa : ℂ) (k : ℝ) (n : Space3) (y : Space3) : ℂ :=
  pa * Complex.exp (Complex.I * (k : ℂ) * ((inner ℝ n y : ℝ) : ℂ))

/-- The differential of the phase `k n·x` (times `i`). -/
private noncomputable def phaseGrad (k : ℝ) (n : Space3) : Space3 →L[ℝ] ℂ :=
  (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ n))

private lemma hasFDerivAt_planeWave (pa : ℂ) (k : ℝ) (n y : Space3) :
    HasFDerivAt (planeWave pa k n) (planeWave pa k n y • phaseGrad k n) y := by
  have hg : HasFDerivAt (fun y : Space3 => Complex.I * (k : ℂ) * ((inner ℝ n y : ℝ) : ℂ))
      (phaseGrad k n) y := by
    have := (phaseGrad k n).hasFDerivAt (x := y)
    convert this using 1
    funext z
    simp [phaseGrad]
  have h := ((Complex.hasDerivAt_exp (Complex.I * (k : ℂ) * ((inner ℝ n y : ℝ) :
      ℂ))).comp_hasFDerivAt
    y hg).const_mul pa
  exact h.congr_fderiv (by simp only [planeWave, smul_smul])

private lemma fderiv_planeWave (pa : ℂ) (k : ℝ) (n y v : Space3) :
    fderiv ℝ (planeWave pa k n) y v =
      planeWave pa k n y * (Complex.I * (k : ℂ) * ((inner ℝ n v : ℝ) : ℂ)) := by
  rw [(hasFDerivAt_planeWave pa k n y).fderiv]
  simp [phaseGrad]

private lemma fderiv_planeWave_single (pa : ℂ) (k : ℝ) (n y : Space3) (i : Fin 3) :
    fderiv ℝ (planeWave pa k n) y (EuclideanSpace.single i 1) =
      Complex.I * (k : ℂ) * (n i : ℂ) * planeWave pa k n y := by
  rw [fderiv_planeWave]
  simp [EuclideanSpace.inner_single_right]
  ring

private lemma gradient_re_mul {p : Space3 → ℂ} {x : Space3} (hp : DifferentiableAt ℝ p x) (c : ℂ)
    (i : Fin 3) :
    gradient (fun y => (p y * c).re) x i = (fderiv ℝ p x (EuclideanSpace.single i 1) * c).re := by
  rw [gradient_apply]
  have e : fderiv ℝ (fun y => (p y * c).re) x = (reMul c).comp (fderiv ℝ p x) :=
    ((reMul c).hasFDerivAt.comp x hp.hasFDerivAt).fderiv
  rw [e]
  simp

/-- **The particle velocity of a source-free harmonic plane wave.** Let `F` be a quiescent fluid,
`ω > 0`, `p = p_a e^{i k n·x}` with `k = ω / c₀`, and let the velocity amplitude `û` be such
that the real fields `Re (p e^{-iωt})` and `Re (û e^{-iωt})` satisfy the source-free linearized
momentum equation `ρ₀ ∂u'/∂t + ∇p' = 0` at every position of `Ω` and every time. Then
`û = p n / (ρ₀ c₀)` at every position of `Ω`.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-7, Eq. (1-7.8), p. 23; §1-8, Eqs. (1-8.12), (1-8.14), p. 28)][pierce1981acoustics]. The book
gives the relation for a traveling plane wave; its derivation from the harmonic momentum
equation with the phase `k n·x` is carried out here. -/
theorem plane_wave_velocity (F : QuiescentFluid) {ω : ℝ} (hω : 0 < ω)
    {Ω : Set Space3} (pa : ℂ) (n : Space3) (û : Space3 → Fin 3 → ℂ)
    (hmom : ∀ x ∈ Ω, ∀ t, ∀ i,
      F.ρ₀ * deriv (fun s => (û x i * phase ω s).re) t +
        gradient (fun y => (planeWave pa (ω / F.c₀) n y * phase ω t).re) x i = 0) :
    ∀ x ∈ Ω, ∀ i, û x i = (n i : ℂ) * planeWave pa (ω / F.c₀) n x / ((F.ρ₀ * F.c₀ : ℝ) : ℂ) := by
  set c0 := F.c₀ with hc0def
  set ρ0 := F.ρ₀ with hρ0def
  have hc0 : 0 < c0 := F.c₀_pos
  have hρ0 : 0 < ρ0 := F.ρ₀_pos
  intro x hx i
  have hpd : DifferentiableAt ℝ (planeWave pa (ω / c0) n) x := (hasFDerivAt_planeWave _ _ _
      x).differentiableAt
  have hZ : (ρ0 : ℂ) * (û x i * (-(Complex.I * ω))) +
      Complex.I * ((ω / c0 : ℝ) : ℂ) * (n i : ℂ) * planeWave pa (ω / c0) n x = 0 := by
    apply eq_zero_of_re_phase hω.ne'
    intro t
    have h := hmom x hx t i
    rw [deriv_re_phasor, gradient_re_mul hpd, fderiv_planeWave_single] at h
    simp only [add_mul, Complex.add_re, Complex.re_ofReal_mul, mul_assoc] at h ⊢
    linarith
  have hne : ((ρ0 * c0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hρ0 hc0).ne'
  rw [eq_div_iff hne]
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hc' : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  push_cast at hZ ⊢
  field_simp at hZ
  have h2 : -(↑ρ0 * û x i * ↑c0) + ↑(n.ofLp i) * planeWave pa (ω / c0) n x = 0 := by
    have h3 : Complex.I * ↑ω * (-(↑ρ0 * û x i * ↑c0) + ↑(n.ofLp i) * planeWave pa (ω / c0) n x) = 0
        := by
      simpa using hZ
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero Complex.I_ne_zero hω')
  field_simp
  linear_combination (-1 : ℂ) * h2

private lemma re_phasor_eq (a : ℂ) (ω t : ℝ) :
    (a * phase ω t).re = a.re * Real.cos (ω * t) + a.im * Real.sin (ω * t) := by
  have h : phase ω t = Complex.exp (((-(ω * t) : ℝ) : ℂ) * Complex.I) := by
    unfold phase; congr 1; push_cast; ring
  rw [h, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [Real.cos_neg, Real.sin_neg]

/-- The average `(ω / 2π) ∫₀^{2π/ω} g` over one period of a function `g` of time with angular
frequency `ω > 0`, for `g` integrable on that period; Lean's integral is `0` otherwise. -/
noncomputable def periodAverage (ω : ℝ) (g : ℝ → ℝ) : ℝ :=
  ω / (2 * Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), g t

private lemma integral_cos_sq_period {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * t) ^ 2 = Real.pi / ω := by
  have := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) (a := 0)
    (b := 2 * Real.pi / ω) hω.ne'
  rw [this, integral_cos_sq]
  have h : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp
  rw [h]
  simp
  field_simp

private lemma integral_sin_sq_period {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * t) ^ 2 = Real.pi / ω := by
  have := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) (a := 0)
    (b := 2 * Real.pi / ω) hω.ne'
  rw [this, integral_sin_sq]
  have h : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp
  rw [h]
  simp
  field_simp

private lemma integral_sin_mul_cos_period {ω : ℝ} (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * t) * Real.cos (ω * t) = 0 := by
  have := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x * Real.cos x) (a := 0)
    (b := 2 * Real.pi / ω) hω.ne'
  rw [this, integral_sin_mul_cos₁]
  have h : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp
  rw [h]
  simp

private lemma periodAverage_re_mul_re {ω : ℝ} (hω : 0 < ω) (a b : ℂ) :
    periodAverage ω (fun t => (a * phase ω t).re * (b * phase ω t).re) =
      (a * (starRingEnd ℂ) b).re / 2 := by
  have e : (fun t => (a * phase ω t).re * (b * phase ω t).re) = fun t =>
      (a.re * b.re) * Real.cos (ω * t) ^ 2 +
        (a.re * b.im + a.im * b.re) * (Real.sin (ω * t) * Real.cos (ω * t)) +
        (a.im * b.im) * Real.sin (ω * t) ^ 2 := by
    funext t; rw [re_phasor_eq, re_phasor_eq]; ring
  unfold periodAverage
  rw [e]
  have hc : IntervalIntegrable (fun t : ℝ => Real.cos (ω * t) ^ 2) MeasureTheory.volume 0 (2 *
      Real.pi / ω) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hs : IntervalIntegrable (fun t : ℝ => Real.sin (ω * t) ^ 2) MeasureTheory.volume 0 (2 *
      Real.pi / ω) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hsc : IntervalIntegrable (fun t : ℝ => Real.sin (ω * t) * Real.cos (ω * t))
      MeasureTheory.volume 0 (2 * Real.pi / ω) := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_add ((hc.const_mul _).add (hsc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_add (hc.const_mul _) (hsc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_period hω, integral_sin_sq_period hω,
    integral_sin_mul_cos_period hω]
  simp [Complex.mul_re]
  field_simp

private lemma sum_sq_eq_one {n : Space3} (hn : ‖n‖ = 1) : ∑ i, n i ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq n
  rw [hn] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma norm_planeWave (pa : ℂ) (k : ℝ) (n y : Space3) : ‖planeWave pa k n y‖ = ‖pa‖ := by
  unfold planeWave
  rw [norm_mul]
  have : Complex.I * (k : ℂ) * ((inner ℝ n y : ℝ) : ℂ) = (((k * inner ℝ n y : ℝ)) : ℂ) * Complex.I
      := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
  simp

/-- The specific acoustic impedance `ρ₀ c₀` of a medium of density `ρ₀` and sound speed `c₀`.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-7, p. 23, below Eq. (1-7.8))][pierce1981acoustics]. -/
noncomputable def specificAcousticImpedance (ρ₀ c₀ : ℝ) : ℝ := ρ₀ * c₀

/-- The specific acoustic impedance of a medium of positive density and sound speed is positive. -/
lemma specificAcousticImpedance_pos {ρ₀ c₀ : ℝ} (hρ : 0 < ρ₀) (hc : 0 < c₀) :
    0 < specificAcousticImpedance ρ₀ c₀ := mul_pos hρ hc

/-- **The characteristic impedance of a plane wave.** In a quiescent fluid `F` with `ρ₀ > 0` and
`c₀ > 0`, if a plane wave of pressure amplitude `p` has the velocity amplitude
`û = p n / (ρ₀ c₀)` for a unit direction `n`, then `p = Z₀ · (n · û)` with `Z₀ = ρ₀ c₀` the
specific acoustic impedance, which is positive.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-7, Eq. (1-7.8) and the paragraph below it, p. 23)][pierce1981acoustics]. -/
theorem plane_wave_impedance (F : QuiescentFluid) {n : Space3} (hn : ‖n‖ = 1)
    {p : ℂ} {û : Fin 3 → ℂ}
    (hû : ∀ i, û i = (n i : ℂ) * p / ((F.ρ₀ * F.c₀ : ℝ) : ℂ)) :
    p = ((specificAcousticImpedance F.ρ₀ F.c₀ : ℝ) : ℂ) * ∑ i, (n i : ℂ) * û i := by
  set c0 := F.c₀ with hc0def
  set ρ0 := F.ρ₀ with hρ0def
  have hc0 : 0 < c0 := F.c₀_pos
  have hρ0 : 0 < ρ0 := F.ρ₀_pos
  have hne : ((ρ0 * c0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hρ0 hc0).ne'
  have hs : ∑ i, (n i : ℂ) * (n i : ℂ) = 1 := by
    have := sum_sq_eq_one hn
    exact_mod_cast (by simpa [sq] using this : ∑ i, n i * n i = 1)
  simp only [hû, specificAcousticImpedance]
  have : ∑ i, (n i : ℂ) * ((n i : ℂ) * p / ((ρ0 * c0 : ℝ) : ℂ)) =
      p / ((ρ0 * c0 : ℝ) : ℂ) * ∑ i, (n i : ℂ) * (n i : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, hs]
  field_simp

/-- **The time-averaged intensity of a plane wave.** For the plane wave `p = p_a e^{i k n·x}`,
`ω > 0`, `k = ω / c₀`, with the velocity amplitude `û = p n / (ρ₀ c₀)`, the time average over one
period of the product `p' u'ᵢ` of the real fields `Re (p e^{-iωt})` and `Re (ûᵢ e^{-iωt})` is
`nᵢ |p_a|² / (2 ρ₀ c₀)`: for a unit direction `n` the time-averaged acoustic intensity is
`|p_a|² / (2 ρ₀ c₀)` in the direction `n`.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-8, Eq. (1-8.9), p. 27; §1-11, Eqs. (1-11.10b), (1-11.11b), p. 41)][pierce1981acoustics]. The
book gives the time average of a product as `½ Re (X̂ Ŷ*)` and the intensity of a plane wave
`n p² / (ρ c)`, where `p` is the instantaneous pressure or, for time averages, the rms pressure.
Here `|p_a|` is the peak amplitude, so `|p_a|² / 2` is the mean square of the pressure. The
evaluation over one period with this modulus is derived here. -/
theorem plane_wave_intensity (F : QuiescentFluid) {ω : ℝ} (hω : 0 < ω)
    (pa : ℂ) (n x : Space3) (û : Fin 3 → ℂ)
    (hû : ∀ i, û i = (n i : ℂ) * planeWave pa (ω / F.c₀) n x / ((F.ρ₀ * F.c₀ : ℝ) : ℂ)) (i : Fin 3)
        :
    periodAverage ω (fun t =>
        (planeWave pa (ω / F.c₀) n x * phase ω t).re * (û i * phase ω t).re) =
      n i * ‖pa‖ ^ 2 / (2 * (F.ρ₀ * F.c₀)) := by
  set c0 := F.c₀ with hc0def
  set ρ0 := F.ρ₀ with hρ0def
  have hc0 : 0 < c0 := F.c₀_pos
  have hρ0 : 0 < ρ0 := F.ρ₀_pos
  rw [periodAverage_re_mul_re hω, hû i]
  set P := planeWave pa (ω / c0) n x with hP
  have hr : ((ρ0 * c0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hρ0 hc0).ne'
  have e : P * (starRingEnd ℂ) ((n i : ℂ) * P / ((ρ0 * c0 : ℝ) : ℂ)) =
      (((n i / (ρ0 * c0) : ℝ)) : ℂ) * ((Complex.normSq P : ℝ) : ℂ) := by
    rw [← Complex.mul_conj]
    simp only [map_div₀, map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [e, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hP, norm_planeWave]
  field_simp

/-- A plane wave `p_a e^{i k n·x}` with a unit direction `n` solves the source-free Helmholtz
equation `Δp + k² p = 0`.

Source: [A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*
(§1-8, Eqs. (1-8.13), (1-8.14), p. 28)][pierce1981acoustics]. The check that the plane wave
solves the equation is derived here. -/
theorem planeWave_helmholtz (pa : ℂ) (k : ℝ) {n : Space3} (hn : ‖n‖ = 1) (x : Space3) :
    Laplacian.laplacian (planeWave pa k n) x + (k : ℂ) ^ 2 * planeWave pa k n x = 0 := by
  have hf : fderiv ℝ (planeWave pa k n) = fun y => planeWave pa k n y • phaseGrad k n :=
    funext fun y => (hasFDerivAt_planeWave pa k n y).fderiv
  have hd : ∀ v w : Space3, fderiv ℝ (fderiv ℝ (planeWave pa k n)) x v w =
      (planeWave pa k n x * phaseGrad k n v) * phaseGrad k n w := by
    intro v w
    rw [hf]
    have := ((hasFDerivAt_planeWave pa k n x).smul_const (phaseGrad k n)).fderiv
    rw [this]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (planeWave pa k n)
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hd, phaseGrad]
  have hs := sum_sq_eq_one hn
  have hs' : ∑ i, (n i : ℂ) * (n i : ℂ) = 1 := by
    exact_mod_cast (by simpa [sq] using hs : ∑ i, n i * n i = 1)
  have : ∀ i : Fin 3, planeWave pa k n x *
        ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ n))) (EuclideanSpace.single i
            1) *
      ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ n))) (EuclideanSpace.single i 1) =
      -((k : ℂ) ^ 2) * planeWave pa k n x * ((n i : ℂ) * (n i : ℂ)) := by
    intro i
    simp [EuclideanSpace.inner_single_right]
    ring_nf
    simp [Complex.I_sq]
  simp only [this]
  rw [← Finset.mul_sum, hs']
  ring


end Acoustics
