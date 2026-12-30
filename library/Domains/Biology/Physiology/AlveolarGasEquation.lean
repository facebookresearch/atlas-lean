/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.AlveolarCarbonDioxide

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alveolar gas equation

`alveolar_gas_equation`: in steady state, the oxygen and carbon dioxide mass balances and the
inspired-volume balance give the mixed alveolar oxygen pressure as
`F P - PACO₂ / R - F PACO₂ (1 - 1 / R) = F P - PACO₂ (F + (1 - F) / R)`, where `F` is the
inspired oxygen fraction, `P` the corrected barometric pressure, `PACO₂` the mixed alveolar
carbon dioxide pressure and `R` the respiratory exchange ratio. The simplified value
`F P - PACO₂ / R` equals it exactly when `R = 1` and is lower than it when `R < 1`.
-/

public section

namespace Domains.Biology.Physiology.AlveolarGasEquation

open Domains.Biology.Physiology.MinuteAlveolarVentilation (alveolarVentilation)
open WantedExt.Biology.AlveolarCarbonDioxideWanted
  (alveolar_carbon_dioxide_inverse_proportionality)

/-- **Alveolar gas equation.** In steady state, let the inspired gas have oxygen fraction $F$ with
$0 < F < 1$ and contain no carbon dioxide, and let $P = P_B - P_{H_2O} > 0$ be the barometric
pressure corrected for saturated water vapour pressure. Let $\dot V_A = (V_T - V_D) f > 0$ be the
expired alveolar ventilation, with tidal volume $V_T$, dead space $V_D$ and respiratory rate $f$,
let $\dot V_{AI}$ be the inspired alveolar ventilation, $\dot V_{O_2} > 0$ the oxygen uptake and
$\dot V_{CO_2} > 0$ the carbon dioxide elimination rate, all volumes under the same conditions,
and let $R = \dot V_{CO_2} / \dot V_{O_2}$ be the respiratory exchange ratio. If the mixed
alveolar partial pressures $P_{AO_2}$ and $P_{ACO_2}$ satisfy the mass balances for oxygen and
carbon dioxide and the volume balance

$$\dot V_{AI} F P - \dot V_A P_{AO_2} = \dot V_{O_2} P, \qquad
\dot V_A P_{ACO_2} = \dot V_{CO_2} P, \qquad
\dot V_{AI} = \dot V_A + \dot V_{O_2} - \dot V_{CO_2},$$

then

$$P_{AO_2} = F P - \frac{P_{ACO_2}}{R} - F P_{ACO_2} \left( 1 - \frac{1}{R} \right)
= F P - P_{ACO_2} \left( F + \frac{1 - F}{R} \right).$$

The simplified value $F P - P_{ACO_2} / R$ equals $P_{AO_2}$ exactly when $R = 1$, and is lower
than it when $R < 1$.

The bound $F < 1$ is the page's; the proof does not use it, since the balances and the comparison
need only $F > 0$.

Source: as stated on the repository page `graph/roadmap/Biology/physiology/respiration/`
`alveolar-gas-equation.md`, which credits [P. J. Peyton, *A modal definition of ideal alveolar
oxygen* (Equation 1 and Appendices 1A–1B)][peyton2023modal] (not read; unverified). -/
theorem alveolar_gas_equation (VT VD f VAI VO₂ VCO₂ PB PH₂O F PAO₂ PACO₂ : ℝ)
    (hF : 0 < F) (_hF1 : F < 1) (hP : 0 < PB - PH₂O) (hVA : 0 < alveolarVentilation VT VD f)
    (hVO₂ : 0 < VO₂) (hVCO₂ : 0 < VCO₂)
    (hO₂ : VAI * F * (PB - PH₂O) - alveolarVentilation VT VD f * PAO₂ = VO₂ * (PB - PH₂O))
    (hCO₂ : alveolarVentilation VT VD f * PACO₂ = VCO₂ * (PB - PH₂O))
    (hvol : VAI = alveolarVentilation VT VD f + VO₂ - VCO₂) :
    let P := PB - PH₂O
    let R := VCO₂ / VO₂
    PAO₂ = F * P - PACO₂ / R - F * PACO₂ * (1 - 1 / R) ∧
      PAO₂ = F * P - PACO₂ * (F + (1 - F) / R) ∧
      (F * P - PACO₂ / R = PAO₂ ↔ R = 1) ∧
      (R < 1 → F * P - PACO₂ / R < PAO₂) := by
  dsimp only
  have hVA0 : alveolarVentilation VT VD f ≠ 0 := hVA.ne'
  have hVO₂0 : VO₂ ≠ 0 := hVO₂.ne'
  have hVCO₂0 : VCO₂ ≠ 0 := hVCO₂.ne'
  -- The carbon dioxide balance gives `PACO₂ = P VCO₂ / VA`.
  have hC := (alveolar_carbon_dioxide_inverse_proportionality VT VD f VCO₂ PB PH₂O PACO₂ hVA
    hVCO₂.le hP hCO₂).1
  have hPACO₂ : 0 < PACO₂ := by rw [hC]; exact mul_pos hP (div_pos hVCO₂ hVA)
  have hR : 0 < VCO₂ / VO₂ := div_pos hVCO₂ hVO₂
  -- The oxygen and volume balances solve for the alveolar oxygen pressure.
  have hA : PAO₂ = ((alveolarVentilation VT VD f + VO₂ - VCO₂) * F * (PB - PH₂O) -
      VO₂ * (PB - PH₂O)) / alveolarVentilation VT VD f := by
    rw [eq_div_iff hVA0, ← hvol]
    linarith
  have hexact : PAO₂ = F * (PB - PH₂O) - PACO₂ / (VCO₂ / VO₂) -
      F * PACO₂ * (1 - 1 / (VCO₂ / VO₂)) := by
    rw [hA, hC]
    field_simp
    ring
  -- The gap between the exact and the simplified value.
  have hgap : PAO₂ - (F * (PB - PH₂O) - PACO₂ / (VCO₂ / VO₂)) =
      F * PACO₂ * (1 / (VCO₂ / VO₂) - 1) := by
    rw [hexact]
    ring
  refine ⟨hexact, by rw [hexact]; ring, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have h0 : F * PACO₂ * (1 / (VCO₂ / VO₂) - 1) = 0 := by rw [← hgap, ← h, sub_self]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (mul_pos hF hPACO₂).ne'
    · exact ((div_eq_one_iff_eq hR.ne').1 (sub_eq_zero.1 h1)).symm
  · have h0 : F * PACO₂ * (1 / (VCO₂ / VO₂) - 1) = 0 := by rw [h]; ring
    linarith
  · have h1 : 0 < F * PACO₂ * (1 / (VCO₂ / VO₂) - 1) :=
      mul_pos (mul_pos hF hPACO₂) (sub_pos.2 (one_lt_one_div hR h))
    linarith

end Domains.Biology.Physiology.AlveolarGasEquation
