/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
# Molecular testing in the SIR model with detection

The coordinates are susceptible, undetected infectious, detected (isolated) infectious, and
recovered, in that order. Only undetected infectious individuals contribute to transmission.
The control is the per-capita testing rate, not the flow of positive tests into isolation.

Source: D. Acemoglu, A. Fallah, A. Giometto, D. Huttenlocher, A. Ozdaglar, F. Parise and
S. Pattathil, *Optimal adaptive testing for epidemic control: Combining molecular and serology
tests*, Automatica 160 (2024), 111391, equations (1)–(2).
https://doi.org/10.1016/j.automatica.2023.111391
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SIRTesting

open Convexity MeasureTheory Set
open scoped ENNReal

/-- Equation (1) in coordinates `(s,u,d,r)`: susceptible individuals become infected at rate
`β s u`, testing isolates at rate `η θ u`, and both infected compartments recover at rate `γ`.
The four derivatives are `-β s u`, `(β s - γ - η θ) u`, `η θ u - γ d`, and `γ (u + d)`. -/
noncomputable def vectorField (β γ η θ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(β * x 0 * x 1), (β * x 0 - γ - η * θ) * x 1,
    η * θ * x 1 - γ * x 2, γ * (x 1 + x 2)]

/-- The four compartment rates in equation (1) sum to zero: testing and recovery transfer
population between compartments without changing its total. -/
theorem vectorField_mass_balance (β γ η θ : ℝ) (x : Fin 4 → ℝ) :
    let v := vectorField β γ η θ x
    v 0 + v 1 + v 2 + v 3 = 0 := by
  change -(β * x 0 * x 1) + (β * x 0 - γ - η * θ) * x 1 +
    (η * θ * x 1 - γ * x 2) + γ * (x 1 + x 2) = 0
  ring

/-- For nonzero undetected prevalence and nonzero sensitivity, the unique rate giving zero
undetected-infection growth is `(β s - γ) / η`. This algebraic identity does not assert that
this rate is nonnegative below the herd-immunity threshold. -/
theorem undetected_rate_zero_iff {β γ η θ : ℝ} {x : Fin 4 → ℝ}
    (hu : x 1 ≠ 0) (hη : η ≠ 0) :
    vectorField β γ η θ x 1 = 0 ↔ θ = (β * x 0 - γ) / η := by
  change (β * x 0 - γ - η * θ) * x 1 = 0 ↔ _
  rw [mul_eq_zero, or_iff_left hu, sub_eq_zero, eq_div_iff hη, mul_comm θ η]
  exact eq_comm

/-- Feasibility in problem (2), with fixed normalized initial state `x₀`. On nonnegative time,
`θ` is nonnegative and locally integrable, and undetected prevalence never exceeds `cap`.
For every coordinate the vector field is integrable on `[0,t]`, and its integral equals the
change from the initial fraction. This integral form allows a jump in `θ` when testing starts.
Simplex-valued states have nonnegative fractions summing to one. -/
structure IsFeasible (β : ℝ → ℝ) (γ η cap : ℝ) (x₀ : StdSimplex ℝ (Fin 4))
    (θ : ℝ → ℝ) (x : ℝ → StdSimplex ℝ (Fin 4)) : Prop where
  rate_nonneg : ∀ t, 0 ≤ t → 0 ≤ θ t
  rate_integrable : ∀ t, 0 ≤ t → IntervalIntegrable θ volume 0 t
  prevalence_le : ∀ t, 0 ≤ t → (x t).weights 1 ≤ cap
  balance : ∀ t, 0 ≤ t → ∀ k : Fin 4,
    let f := fun z => vectorField (β z) γ η (θ z) (x z).weights k
    IntervalIntegrable f volume 0 t ∧ (x t).weights k = x₀.weights k + ∫ z in 0..t, f z

/-- The integral balance fixes every initial fraction: a feasible path starts at `x₀`. -/
theorem IsFeasible.initial_eq {β θ : ℝ → ℝ} {γ η cap : ℝ} {x₀ : StdSimplex ℝ (Fin 4)}
    {x : ℝ → StdSimplex ℝ (Fin 4)} (h : IsFeasible β γ η cap x₀ θ x) : x 0 = x₀ := by
  apply StdSimplex.ext
  ext k
  simpa using (h.balance 0 le_rfl k).2

/-- The objective of problem (2) is the integral of the nonnegative testing rate over all
nonnegative time. The extended integral allows infinite cost. Outside the admissible class
`ENNReal.ofReal` takes the positive part of the rate. -/
noncomputable def testingCost (θ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (θ t)

end Domains.Biology.Epidemiology.SIRTesting
