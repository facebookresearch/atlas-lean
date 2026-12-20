/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The classical quasigeostrophic channel

Streamfunctions, potential vorticity, iterated channel integrals and wall identities on a beta-plane
channel.

## i. Overview

The coordinates are time, zonal position and meridional position, in that order. A field is a
representative on the ambient space; smoothness is required only on an open neighborhood of the
spacetime channel. Periodicity on the closed fundamental rectangle is expressed by matching the
jets through order three at the two zonal ends. Values outside that neighborhood are immaterial.

## ii. Key results

For a smooth extension, `wall_derivatives` proves that both tangential derivatives exist and
vanish on a zero wall trace, including at the corners. `zonal_transport_eq_zero` integrates the
zonal velocity across the channel.
`energy` and `enstrophy` are integrals over the rectangle, not pointwise flux divergences.

## iii. Table of contents

* A. Fields and the channel equation
* B. Iterated channel integrals and wall traces

## iv. References

* G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., §§5.3 and 5.6.
* MIT OpenCourseWare 12.820, *Turbulence in the Ocean and Atmosphere*, spring 2007, chapter 7,
  “Conserved properties” (energy and potential enstrophy).
-/

@[expose] public noncomputable section

namespace EarthScience.QGChannel

open Set

/-! ## A. Fields and the channel equation -/

/-- A real field `f t x y` of time and two spatial coordinates. -/
abbrev Field := ℝ → ℝ → ℝ → ℝ

/-- The field as a function of one point of spacetime: `joint f (t, x, y) = f t x y`. -/
def joint (f : Field) (p : ℝ × ℝ × ℝ) : ℝ := f p.1 p.2.1 p.2.2

/-- The time derivative `∂f/∂t` with position held fixed, taken to be `0` where `f` is not
differentiable in `t`. -/
def dt (f : Field) : Field := fun t x y ↦ deriv (fun s ↦ f s x y) t

/-- The zonal derivative `∂f/∂x` with time and meridional position held fixed, taken to be `0`
where `f` is not differentiable in `x`. -/
def dx (f : Field) : Field := fun t x y ↦ deriv (fun z ↦ f t z y) x

/-- The meridional derivative `∂f/∂y` with time and zonal position held fixed, taken to be `0`
where `f` is not differentiable in `y`. -/
def dy (f : Field) : Field := fun t x y ↦ deriv (f t x) y

/-- Joint `C³` regularity near the spacetime channel: there is an open set `U ⊆ ℝ³` containing
`I × [0, Lx] × [0, Ly]` on which `(t, x, y) ↦ ψ t x y` is `C³`. -/
def SmoothNear (I : Set ℝ) (Lx Ly : ℝ) (ψ : Field) : Prop :=
  ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ I ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) ⊆ U ∧
    ContDiffOn ℝ 3 (joint ψ) U

/-- Periodic identification of `x = 0` with `x = Lx`: the value (order zero) and every
joint derivative through order three agree there at each time and meridional position. -/
def PeriodicSeam (I : Set ℝ) (Lx Ly : ℝ) (ψ : Field) : Prop :=
  ∀ t ∈ I, ∀ y ∈ Icc 0 Ly, ∀ j : ℕ, j ≤ 3 →
    iteratedFDeriv ℝ j (joint ψ) (t, 0, y) = iteratedFDeriv ℝ j (joint ψ) (t, Lx, y)

/-- The streamfunction is zero on the southern wall (`y = 0`) and the northern wall (`y = Ly`)
at every time in `I`. -/
def ZeroWalls (I : Set ℝ) (Lx Ly : ℝ) (ψ : Field) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Icc 0 Lx, ψ t x 0 = 0 ∧ ψ t x Ly = 0

/-- Single-layer potential vorticity `q = ψ_xx + ψ_yy − ψ / Ld² + β y`: the spatial Laplacian
minus the deformation term, plus planetary vorticity `β y`, with the derivatives of `dx` and
`dy`. -/
def potentialVorticity (Ld β : ℝ) (ψ : Field) : Field := fun t x y ↦
  dx (dx ψ) t x y + dy (dy ψ) t x y - ψ t x y / Ld ^ 2 + β * y

/-- Potential-vorticity transport residual `q_t + ψ_x q_y − ψ_y q_x` for a given pair of fields;
the velocity is `(-ψ_y, ψ_x)`. -/
def transportResidual (ψ q : Field) : Field := fun t x y ↦
  dt q t x y + dx ψ t x y * dy q t x y - dy ψ t x y * dx q t x y

/-! ## B. Iterated channel integrals and wall traces -/

/-- Total channel energy `(1/2) ∫₀^Lx ∫₀^Ly (ψ_x² + ψ_y² + ψ²/Ld²) dy dx`, an iterated
interval integral, each integral taken to be `0` when its integrand is not integrable. -/
def energy (Lx Ly Ld : ℝ) (ψ : Field) (t : ℝ) : ℝ :=
  (∫ x in 0..Lx, ∫ y in 0..Ly,
    (dx ψ t x y) ^ 2 + (dy ψ t x y) ^ 2 + (ψ t x y) ^ 2 / Ld ^ 2) / 2

/-- Total channel potential enstrophy `(1/2) ∫₀^Lx ∫₀^Ly q² dy dx` of the full potential
vorticity, planetary contribution included, an iterated interval integral, each integral taken
to be `0` when its integrand is not integrable. -/
def enstrophy (Lx Ly Ld β : ℝ) (ψ : Field) (t : ℝ) : ℝ :=
  (∫ x in 0..Lx, ∫ y in 0..Ly, (potentialVorticity Ld β ψ t x y) ^ 2) / 2

/-- For an open time set `I`, `0 < Lx`, `0 ≤ Ly` and a streamfunction that is `C³` near the
channel and vanishes on both walls, the ambient time and zonal derivatives exist and equal zero
on both walls, including at the zonal endpoints. -/
lemma wall_derivatives {I : Set ℝ} {Lx Ly : ℝ} {ψ : Field} (hI : IsOpen I) (hLx : 0 < Lx)
    (hLy : 0 ≤ Ly) (hs : SmoothNear I Lx Ly ψ) (hw : ZeroWalls I Lx Ly ψ)
    {t x y : ℝ} (ht : t ∈ I) (hx : x ∈ Icc 0 Lx) (hy : y = 0 ∨ y = Ly) :
    HasDerivAt (fun s ↦ ψ s x y) 0 t ∧ HasDerivAt (fun z ↦ ψ t z y) 0 x := by
  have wall (s : ℝ) (hsI : s ∈ I) (z : ℝ) (hz : z ∈ Icc 0 Lx) : ψ s z y = 0 := by
    rcases hy with rfl | rfl
    · exact (hw s hsI z hz).1
    · exact (hw s hsI z hz).2
  constructor
  · exact ((hasDerivWithinAt_const t I (0 : ℝ)).congr_of_mem
      (fun s hsI ↦ wall s hsI x hx) ht).hasDerivAt (hI.mem_nhds ht)
  · obtain ⟨U, hU, hsub, hreg⟩ := hs
    have hyI : y ∈ Icc 0 Ly := by
      rcases hy with rfl | rfl
      · exact ⟨le_rfl, hLy⟩
      · exact ⟨hLy, le_rfl⟩
    have hpt : (t, x, y) ∈ U := hsub ⟨ht, hx, hyI⟩
    have hdiff : DifferentiableAt ℝ (joint ψ) (t, x, y) :=
      (hreg.contDiffAt (hU.mem_nhds hpt)).differentiableAt (by decide)
    have hline : DifferentiableAt ℝ (fun z : ℝ ↦ (t, z, y)) x := by fun_prop
    have hamb : DifferentiableAt ℝ (fun z ↦ ψ t z y) x := by
      change DifferentiableAt ℝ ((joint ψ) ∘ fun z : ℝ ↦ (t, z, y)) x
      exact hdiff.comp x hline
    have hzero := (hasDerivWithinAt_const x (Icc 0 Lx) (0 : ℝ)).congr_of_mem
      (fun z hz ↦ wall t ht z hz) hx
    exact hamb.hasDerivAt.congr_deriv
      ((uniqueDiffOn_Icc hLx x hx).eq_deriv _ hamb.hasDerivAt.hasDerivWithinAt hzero)

/-- For `0 < Ly` and a streamfunction that is `C³` near the channel and vanishes on both walls,
the net zonal transport across a fixed cross-section is zero: integrating `−ψ_y` gives the
streamfunction on the lower wall minus its value on the upper wall. -/
lemma zonal_transport_eq_zero {I : Set ℝ} {Lx Ly : ℝ} {ψ : Field} (hLy : 0 < Ly)
    (hs : SmoothNear I Lx Ly ψ) (hw : ZeroWalls I Lx Ly ψ) {t x : ℝ} (ht : t ∈ I)
    (hx : x ∈ Icc 0 Lx) : (∫ y in 0..Ly, -dy ψ t x y) = 0 := by
  obtain ⟨U, hU, hsub, hreg⟩ := hs
  let line (y : ℝ) : ℝ × ℝ × ℝ := (t, x, y)
  let S := line ⁻¹' U
  have hopen : IsOpen S := hU.preimage (show Continuous line by dsimp [line]; fun_prop)
  have hline : ContDiff ℝ 3 line := by
    change ContDiff ℝ 3 (fun y : ℝ ↦ (t, x, y))
    fun_prop
  have hslice : ContDiffOn ℝ 3 (ψ t x) S :=
    hreg.comp hline.contDiffOn (fun _ h ↦ h)
  have hinc : uIcc 0 Ly ⊆ S := by
    rw [uIcc_of_le hLy.le]
    exact fun y hy ↦ hsub (show (t, x, y) ∈ I ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly) from ⟨ht, hx, hy⟩)
  have hdiff := fun y (hy : y ∈ uIcc 0 Ly) ↦
    (hslice.contDiffAt (hopen.mem_nhds (hinc hy))).differentiableAt (by decide)
  have hcont := (hslice.continuousOn_deriv_of_isOpen hopen (by decide)).mono hinc
  rw [intervalIntegral.integral_neg]
  change -(∫ y in 0..Ly, deriv (ψ t x) y) = 0
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hcont.intervalIntegrable,
    (hw t ht x hx).1, (hw t ht x hx).2]
  simp

end EarthScience.QGChannel
