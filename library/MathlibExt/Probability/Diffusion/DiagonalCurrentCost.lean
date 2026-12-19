/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dissipation of a current with diagonal diffusion

A positive diagonal diffusion tensor weights the squared components of a probability current.
For a positive density and finite dissipation, the integral vanishes precisely when the whole
current vanishes almost everywhere. No differential equation or boundary condition is needed.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- For finitely many components, `diagonalCurrentCost D ρ J` is the sum of `Jᵢ² / (Dᵢ ρ)`.
It is the local dissipation for positive diffusivities `Dᵢ` and positive density `ρ`.
The expression uses real division (a term with zero denominator is zero).

Sources: Lan, Sartori, Neumann, Sourjik and Tu, *Nature Physics* 8 (2012), equation (6),
<https://doi.org/10.1038/nphys2276>; the finite-component form is generalized here. -/
noncomputable def diagonalCurrentCost {ι : Type*} [Fintype ι] (D : ι → ℝ) (ρ : ℝ) (J : ι → ℝ) : ℝ :=
  ∑ i, J i ^ 2 / (D i * ρ)

/-- The finite sum of the squared currents divided by `Dᵢ ρ` is nonnegative whenever
all diffusivities and the density are nonnegative, including zero under totalized division.

Sources: Derived here from Lan et al., equation (6), <https://doi.org/10.1038/nphys2276>. -/
theorem diagonalCurrentCost_nonneg {ι : Type*} [Fintype ι] {D : ι → ℝ} {ρ : ℝ}
    (hD : ∀ i, 0 ≤ D i) (hρ : 0 ≤ ρ) (J : ι → ℝ) : 0 ≤ diagonalCurrentCost D ρ J :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (hD i) hρ)

/-- For any measure, finitely many strictly positive diffusivities, an almost everywhere positive
real density, and currents whose summed cost is integrable, the integral of the cost is zero if
and only if almost everywhere all current components vanish. Normalization is not required.

Sources: Derived here from the squared-current expression of Lan et al., equation (6),
<https://doi.org/10.1038/nphys2276>. -/
theorem integral_diagonalCurrentCost_eq_zero_iff {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {D : ι → ℝ} {ρ : X → ℝ} {J : X → ι → ℝ} (hD : ∀ i, 0 < D i)
    (hρ : ∀ᵐ x ∂μ, 0 < ρ x) (hfin : Integrable (fun x ↦ diagonalCurrentCost D (ρ x) (J x)) μ) :
    (∫ x, diagonalCurrentCost D (ρ x) (J x) ∂μ) = 0 ↔ ∀ᵐ x ∂μ, ∀ i, J x i = 0 := by
  have hn : 0 ≤ᵐ[μ] (fun x ↦ diagonalCurrentCost D (ρ x) (J x)) :=
    hρ.mono fun x hx ↦ diagonalCurrentCost_nonneg (fun i ↦ (hD i).le) hx.le (J x)
  rw [integral_eq_zero_iff_of_nonneg_ae hn hfin]
  constructor
  · intro hz
    filter_upwards [hz, hρ] with x hx hp
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun j ↦ J x j ^ 2 / (D j * ρ x))
      (fun j _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hD j) hp).le)).1 hx i (Finset.mem_univ i)
    simpa [(mul_pos (hD i) hp).ne'] using h
  · intro hz
    filter_upwards [hz] with x hx
    simp [diagonalCurrentCost, hx]

end ProbabilityTheory
