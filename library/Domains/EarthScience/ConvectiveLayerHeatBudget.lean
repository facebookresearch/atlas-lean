/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Heat balance in a convective layer

This predicate describes the energy constraint for one adjustment step. The choice of
layers, the lapse-rate constraint and the iteration lie outside its scope.
-/

open MeasureTheory

namespace EarthScience

/-- **Manabe–Strickler heat budget.** Consider a layer whose lapse rate would exceed
the critical value without convective adjustment. The top, base and ground pressures
satisfy `0 < pTop < pBase ≤ pSurface`. The specific heat of air at constant pressure
`cp` and gravitational acceleration `g` are positive constants.

The radiative and adjusted net temperature tendencies `R` and `N` must be integrable
in pressure over the layer. Only their values on this interval matter. Integrating
each from top to base and multiplying by `cp / g` gives the two heating rates per unit
area. For a detached layer they agree. When the base reaches the ground, the adjusted
rate includes the additional surface flux `S₀ - F₀`.

The surface stores no heat. The inputs `S₀` and `F₀` are net downward solar and net
upward longwave fluxes at the ground. The caller uses the updated ground temperature
for the upward emission in `F₀`.

Source: [S. Manabe and R. F. Strickler, *Thermal Equilibrium of the Atmosphere with a
Convective Adjustment* (§2b, p. 363, procedure 1, (4) and (5a),
footnote 1)][manabeStrickler1964]. -/
@[expose] public def ConvectiveLayerHeatBudget (pTop pBase pSurface cp g : ℝ)
    (R N : ℝ → ℝ) (S₀ F₀ : ℝ) : Prop :=
  0 < pTop ∧ pTop < pBase ∧ pBase ≤ pSurface ∧ 0 < cp ∧ 0 < g ∧
    IntervalIntegrable R volume pTop pBase ∧ IntervalIntegrable N volume pTop pBase ∧
    cp / g * (∫ p in pTop..pBase, N p) =
      cp / g * (∫ p in pTop..pBase, R p) + (if pBase = pSurface then S₀ - F₀ else 0)

end EarthScience
