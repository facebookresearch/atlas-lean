/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs

/-!
# One-dimensional blood-flow model with viscous damping and a power-law tube law

This module defines the data of the one-dimensional blood-flow model with viscous damping and
a power-law tube law (`ModelData`) and constructs the model
(`one_dimensional_blood_flow_model_with_viscous_damping`): its tube law, its conservative
pressure `P(a) = P₀ a^γ` with `γ = β / 2 + 1`, the partial quotients `m² / A` and `m / A`
(defined at positive area only), the vacuum predicate and the classical solution predicate.
`one_lt_pressureExponent` states that the exponent `γ` exceeds `1`.

## References

* T. Li and K. Zhao, "Global existence and long-time behavior of entropy weak solutions to a
  quasilinear hyperbolic blood flow model", Networks and Heterogeneous Media 6(4) (2011),
  625–646, https://doi.org/10.3934/nhm.2011.6.625: the source that the docstring of
  `one_dimensional_blood_flow_model_with_viscous_damping` credits.
-/

@[expose] public section

namespace WantedExt.Biology.BloodFlowWanted

open scoped NNReal

structure ModelData where
  pressureCoefficient : ℝ
  pressureExponent : ℝ
  tubePressure : ℝ≥0 → ℝ
  conservativePressure : ℝ≥0 → ℝ
  momentumFlux : ℝ≥0 → ℝ → Option ℝ
  dampingQuotient : ℝ≥0 → ℝ → Option ℝ
  isVacuum : ℝ≥0 → Prop
  isSolution : (ℝ → ℝ → ℝ≥0) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop

/-- The one-dimensional blood-flow model with viscous damping and a power-law tube
law is the data consisting of the following pressure laws, partial quotients,
vacuum predicate, and classical solution predicate. Fix `ρ > 0`, `α ≥ 1`, `μ > 0`,
`Aᵣ > 0`, `G₀ > 0`, and `β > 0`; `μ` is the damping coefficient proportional to
fluid viscosity. For nonnegative area `a`, the tube law is
`p(a) = G₀ ((a / Aᵣ)^(β / 2) - 1)`, and the conservative pressure is
`P(a) = P₀ a^γ`, where `P₀ = β G₀ / ((β + 2) ρ Aᵣ^(β / 2))` and
`γ = β / 2 + 1`. The inequality `γ > 1` is a consequence of `β > 0`.

The unknowns are `A : ℝ → ℝ → ℝ≥0` and `m u : ℝ → ℝ → ℝ`, with position first
and time second; `u` denotes the cross-section-averaged axial velocity. A triple
is a classical solution precisely when `m = A u` everywhere and, wherever
`A > 0`, the indicated partial derivatives exist and satisfy
`A_t + m_x = 0` and `m_t + α (m² / A)_x + P(A)_x = -μ m / A`.
The spatial derivative of the partial momentum flux is represented by a real
function agreeing with that flux on a neighborhood of the position in question,
with time fixed, and having the indicated derivative there.

An area is vacuum precisely when it is zero. Both quotients are represented by
`some` of their real formulas at positive area and by `none` at vacuum; they
receive no real value there. No balance law is imposed at vacuum.

The hypotheses on `ρ`, `α`, `μ`, `Aᵣ`, `G₀` and `β` are the source's parameter
ranges and are not used: the formulas define the data for all real parameters.

Source: T. Li and K. Zhao, "Global existence and long-time behavior of entropy
weak solutions to a quasilinear hyperbolic blood flow model", Networks and
Heterogeneous Media 6(4) (2011), 625–646,
https://doi.org/10.3934/nhm.2011.6.625, Section 1, pp. 626–627, systems (1) and
(2), the tube law, pressure function (3), and definition of vacuum. -/
noncomputable def one_dimensional_blood_flow_model_with_viscous_damping
    (ρ α μ Aᵣ G₀ β : ℝ)
    (_hρ : 0 < ρ) (_hα : 1 ≤ α) (_hμ : 0 < μ)
    (_hAᵣ : 0 < Aᵣ) (_hG₀ : 0 < G₀) (_hβ : 0 < β) :
    { model : ModelData //
      model.pressureCoefficient = β * G₀ / ((β + 2) * ρ * Real.rpow Aᵣ (β / 2)) ∧
      model.pressureExponent = β / 2 + 1 ∧
      (∀ a : ℝ≥0,
        model.tubePressure a = G₀ * (Real.rpow ((a : ℝ) / Aᵣ) (β / 2) - 1)) ∧
      (∀ a : ℝ≥0, model.conservativePressure a =
        model.pressureCoefficient * Real.rpow (a : ℝ) model.pressureExponent) ∧
      (∀ (a : ℝ≥0) (q : ℝ), model.momentumFlux a q =
        if 0 < a then some (q ^ 2 / (a : ℝ)) else none) ∧
      (∀ (a : ℝ≥0) (q : ℝ), model.dampingQuotient a q =
        if 0 < a then some (q / (a : ℝ)) else none) ∧
      (∀ a : ℝ≥0, model.isVacuum a ↔ a = 0) ∧
      ∀ (A : ℝ → ℝ → ℝ≥0) (m u : ℝ → ℝ → ℝ), model.isSolution A m u ↔
        (∀ x t : ℝ, m x t = (A x t : ℝ) * u x t) ∧
        ∀ x t : ℝ, 0 < A x t →
          ∃ a_t m_x m_t flux_x pressure_x v : ℝ, ∃ f : ℝ → ℝ,
            HasDerivAt (fun s => (A x s : ℝ)) a_t t ∧
            HasDerivAt (fun y => m y t) m_x x ∧
            HasDerivAt (fun s => m x s) m_t t ∧
            (∀ᶠ y in nhds x, model.momentumFlux (A y t) (m y t) = some (f y)) ∧
            HasDerivAt f flux_x x ∧
            HasDerivAt (fun y => model.conservativePressure (A y t)) pressure_x x ∧
            model.dampingQuotient (A x t) (m x t) = some v ∧
            a_t + m_x = 0 ∧
            m_t + α * flux_x + pressure_x = -μ * v } :=
  let coefficient : ℝ := β * G₀ / ((β + 2) * ρ * Real.rpow Aᵣ (β / 2))
  let exponent : ℝ := β / 2 + 1
  let pressure : ℝ≥0 → ℝ := fun a => coefficient * Real.rpow (a : ℝ) exponent
  let flux : ℝ≥0 → ℝ → Option ℝ := fun a q => if 0 < a then some (q ^ 2 / (a : ℝ)) else none
  let damping : ℝ≥0 → ℝ → Option ℝ := fun a q => if 0 < a then some (q / (a : ℝ)) else none
  ⟨{ pressureCoefficient := coefficient
     pressureExponent := exponent
     tubePressure := fun a => G₀ * (Real.rpow ((a : ℝ) / Aᵣ) (β / 2) - 1)
     conservativePressure := pressure
     momentumFlux := flux
     dampingQuotient := damping
     isVacuum := fun a => a = 0
     isSolution := fun A m u =>
      (∀ x t : ℝ, m x t = (A x t : ℝ) * u x t) ∧
      ∀ x t : ℝ, 0 < A x t →
        ∃ a_t m_x m_t flux_x pressure_x v : ℝ, ∃ f : ℝ → ℝ,
          HasDerivAt (fun s => (A x s : ℝ)) a_t t ∧
          HasDerivAt (fun y => m y t) m_x x ∧
          HasDerivAt (fun s => m x s) m_t t ∧
          (∀ᶠ y in nhds x, flux (A y t) (m y t) = some (f y)) ∧
          HasDerivAt f flux_x x ∧
          HasDerivAt (fun y => pressure (A y t)) pressure_x x ∧
          damping (A x t) (m x t) = some v ∧
          a_t + m_x = 0 ∧
          m_t + α * flux_x + pressure_x = -μ * v },
    rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl,
    fun _ _ _ => Iff.rfl⟩

/-- **The pressure exponent exceeds one.** For `ρ > 0`, `α ≥ 1`, `μ > 0`, `Aᵣ > 0`, `G₀ > 0` and
`β > 0`, the exponent `γ = β / 2 + 1` of the conservative pressure `P(a) = P₀ a^γ` of the
one-dimensional blood-flow model with viscous damping and a power-law tube law satisfies
`γ > 1`.

Source: derived here from `β > 0`. -/
theorem one_lt_pressureExponent (ρ α μ Aᵣ G₀ β : ℝ)
    (hρ : 0 < ρ) (hα : 1 ≤ α) (hμ : 0 < μ)
    (hAᵣ : 0 < Aᵣ) (hG₀ : 0 < G₀) (hβ : 0 < β) :
    1 < (one_dimensional_blood_flow_model_with_viscous_damping ρ α μ Aᵣ G₀ β
      hρ hα hμ hAᵣ hG₀ hβ).1.pressureExponent := by
  rw [(one_dimensional_blood_flow_model_with_viscous_damping ρ α μ Aᵣ G₀ β
    hρ hα hμ hAᵣ hG₀ hβ).2.2.1]
  linarith

end WantedExt.Biology.BloodFlowWanted
