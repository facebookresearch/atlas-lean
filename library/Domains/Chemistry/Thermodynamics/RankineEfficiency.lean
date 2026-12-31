/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Ideal Rankine cycle efficiency

Count turbine work as output and pump work as input. The four specific energy
balances give two ways to compute net work, from shaft work or from heat exchanges.
-/

namespace Domains.Chemistry.Thermodynamics.RankineCycle

/-- In an ideal Rankine cycle let `h₁, h₂, h₃, h₄` be the specific enthalpies at the inlets
of the pump, boiler, turbine and condenser, respectively. Assume steady flow with negligible
changes in kinetic and potential energy. The adiabatic pump takes work `wp = h₂ - h₁` and
the adiabatic turbine delivers work `wt = h₃ - h₄`. With no shaft work in either heat exchanger,
the boiler receives `qin = h₃ - h₂` and the condenser rejects `qout = h₄ - h₁`. All quantities
are real and measured per unit mass.

Derived here for signed data, the net work `wnet = wt - wp` equals both
`(h₃ - h₄) - (h₂ - h₁)` and `qin - qout`. Only the efficiency claim assumes `0 < qin`.
Then `η = wnet / qin` equals both `((h₃ - h₄) - (h₂ - h₁)) / (h₃ - h₂)` and
`1 - (h₄ - h₁) / (h₃ - h₂)`. The notes use states `f, a, d, e` for `1, 2, 3, 4`
and count heat into the condenser fluid as positive, so their `q₁` is `-qout`.

Source: [E. M. Greitzer, Z. S. Spakovszky and I. A. Waitz, *16.Unified: Thermodynamics and
Propulsion*, MIT, Fall 2008 (version 6.2, §2.5.2, Eq. (2.11) and the following specific
balance, §8.6, heat exchanges and both efficiency formulas after
Fig. 8.13)][greitzer2008unified62]. -/
public theorem efficiency_from_enthalpies (h₁ h₂ h₃ h₄ wp qin wt qout : ℝ)
    (hp : wp = h₂ - h₁) (hin : qin = h₃ - h₂) (ht : wt = h₃ - h₄) (hout : qout = h₄ - h₁) :
    let wnet := wt - wp
    wnet = (h₃ - h₄) - (h₂ - h₁) ∧ wnet = qin - qout ∧
      (0 < qin →
        let η := wnet / qin
        η = ((h₃ - h₄) - (h₂ - h₁)) / (h₃ - h₂) ∧ η = 1 - (h₄ - h₁) / (h₃ - h₂)) := by
  have hwork : wt - wp = (h₃ - h₄) - (h₂ - h₁) := by rw [ht, hp]
  have hheat : wt - wp = qin - qout := by rw [hwork, hin, hout, sub_sub_sub_comm]
  refine ⟨hwork, hheat, fun hpos => ?_⟩
  have he : (wt - wp) / qin = ((h₃ - h₄) - (h₂ - h₁)) / (h₃ - h₂) := by rw [hwork, hin]
  have hr : (wt - wp) / qin = 1 - (h₄ - h₁) / (h₃ - h₂) := by
    rw [hheat, sub_div, div_self hpos.ne', hin, hout]
  exact ⟨he, hr⟩

end Domains.Chemistry.Thermodynamics.RankineCycle
