/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The boundary of `Omega` in the one-point compactification of the complex
plane, so a boundary point at infinity is retained. -/
def extendedBoundary (Omega : Set ℂ) : Set (OnePoint ℂ) :=
  frontier ((fun z : ℂ => (z : OnePoint ℂ)) '' Omega)

/-- The domain is open and simply connected, with at least two distinct boundary points in the
extended complex plane. -/
def AdmissibleDomain (Omega : Set ℂ) : Prop :=
  IsOpen Omega ∧ IsSimplyConnected Omega ∧
    ∃ a ∈ extendedBoundary Omega, ∃ b ∈ extendedBoundary Omega, a ≠ b

/-- A holomorphic conformal bijection from an open, simply connected `Omega ⊆ ℂ` with at least two
distinct boundary points in the extended complex plane (`AdmissibleDomain`) onto the open unit disk.
The global function is constrained only on `Omega`. -/
def IsConformalEquivToUnitDisk (Omega : Set ℂ) (phi : ℂ → ℂ) : Prop :=
  AdmissibleDomain Omega ∧
    BijOn phi Omega (ball 0 1) ∧
    ∀ z ∈ Omega, DifferentiableAt ℂ phi z ∧ deriv phi z ≠ 0

/-- The area integral `∫_Omega |phi'(z)|^p dA(z)`. -/
def derivativePowerIntegral (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Omega, ENNReal.ofReal (Real.rpow ‖deriv phi z‖ p) ∂volume

/-- Finiteness of the derivative-power area integral. -/
def DerivativeIntegrable (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : Prop :=
  derivativePowerIntegral Omega phi p < ∞

/-- Integrability at `p` for every open, simply connected `Omega ⊆ ℂ` with at least two distinct
boundary points in the extended complex plane and every conformal map of `Omega` onto the open unit
disk. -/
def UniversalIntegrability (p : ℝ) : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi → DerivativeIntegrable Omega phi p

/-- Brennan's conjecture: for every `p` with `4 / 3 < p < 4`, the derivative of every conformal map
from an open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points in the
extended complex plane onto the open unit disk is `p`-integrable over `Omega`
(`UniversalIntegrability p`). -/
def conjecture : Prop :=
  ∀ p : ℝ, 4 / 3 < p → p < 4 → UniversalIntegrability p

/-- Real exponents satisfying universal integrability, embedded in the
extended real line before taking a supremum. -/
def admissibleExponentSet : Set EReal :=
  (fun p : ℝ => (p : EReal)) '' {p | UniversalIntegrability p}

/-- Brennan's exponent `B_Bre`, the supremum of universally admissible real
exponents in the complete lattice `EReal`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def B_Bre : EReal :=
  sSup admissibleExponentSet

/-- Optimization Problems constant (not read; unverified): `C67 := B_Bre`. -/
def C67 : EReal :=
  B_Bre

/-- The change-of-variables identity behind the source's trivial `p = 2` row (not read; unverified):
for every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points in the
extended complex plane and every conformal map `phi` of `Omega` onto the open unit disk
(`IsConformalEquivToUnitDisk`), the derivative-square area integral over `Omega` equals the area
`pi` of the disk. -/
def conformalDerivativeSquareIntegral : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi →
      derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi

/-- The table's trivial lower bound `2 ≤ C67` (not read; unverified). -/
def trivialLowerBound : Prop :=
  (2 : EReal) ≤ C67

end

end MathlibExt.Analysis.BrennanIntegrabilityWanted
