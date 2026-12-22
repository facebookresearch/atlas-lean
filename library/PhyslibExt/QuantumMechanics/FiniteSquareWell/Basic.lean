/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The finite square well

## i. Overview

Bound states are nonzero square-integrable solutions that match in value and first derivative
at the interfaces. The potential and both dimensionless phases use real physical parameters.
-/

open Set Filter Topology MeasureTheory

namespace WantedExt.Physics

/-- The finite square well of depth $V_0$ and half-width $a$: $V(x) = -V_0$ for $|x| < a$, and
$V(x) = 0$ otherwise, including at the interfaces. -/
@[expose] public noncomputable def finiteSquareWellPotential (a V₀ x : ℝ) : ℝ :=
  if |x| < a then -V₀ else 0

/-- Square-integrable Schrödinger solutions, including zero, with matching first derivatives; the
equation holds at every $x \neq \pm a$. -/
@[expose] public def IsFiniteSquareWellSolution (m ħ a V₀ E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  MemLp ψ 2 volume ∧ ContDiff ℝ 1 ψ ∧
    ∀ x : ℝ, x ≠ -a → x ≠ a →
      DifferentiableAt ℝ (deriv ψ) x ∧
        (-(ħ ^ 2 / (2 * m)) : ℂ) * deriv (deriv ψ) x +
          (finiteSquareWellPotential a V₀ x : ℂ) * ψ x = (E : ℂ) * ψ x

/-- A bound state is a nonzero square-integrable Schrödinger solution. -/
@[expose] public def IsFiniteSquareWellBoundState (m ħ a V₀ E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ψ ≠ 0 ∧ IsFiniteSquareWellSolution m ħ a V₀ E ψ

/-- The set of bound-state energies. -/
@[expose] public def finiteSquareWellEnergies (m ħ a V₀ : ℝ) : Set ℝ :=
  {E | ∃ ψ : ℝ → ℂ, IsFiniteSquareWellBoundState m ħ a V₀ E ψ}

/-- The dimensionless well depth $z_0 = a \sqrt{2 m V_0} / \hbar$. -/
@[expose] public noncomputable def finiteSquareWellDepthPhase (m ħ a V₀ : ℝ) : ℝ :=
  a * Real.sqrt (2 * m * V₀) / ħ

/-- The dimensionless interior wave number $z(E) = a \sqrt{2 m (E + V_0)} / \hbar$. -/
@[expose] public noncomputable def finiteSquareWellPhase (m ħ a V₀ E : ℝ) : ℝ :=
  a * Real.sqrt (2 * m * (E + V₀)) / ħ

end WantedExt.Physics
