/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.AlveolarGasEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the alveolar gas equation
-/

namespace DomainsTest.Biology.Physiology.AlveolarGasEquation

open Domains.Biology.Physiology.MinuteAlveolarVentilation (alveolarVentilation)
open Domains.Biology.Physiology.AlveolarGasEquation

-- Tidal volume 0.5 L, dead space 0.1 L and 10 breaths per minute give 4 L/min of alveolar
-- ventilation. With corrected pressure 747 - 47 = 700 mmHg, oxygen uptake 0.25 L/min, carbon
-- dioxide output 0.2 L/min (so R = 0.8) and inspired oxygen fraction 0.2, the balances give
-- PACO₂ = 35 mmHg and PAO₂ = 98 mmHg, above the simplified value 96.25 mmHg.
example (PAO₂ PACO₂ : ℝ)
    (hO₂ : 4.05 * 0.2 * (747 - 47) - alveolarVentilation 0.5 0.1 10 * PAO₂ = 0.25 * (747 - 47))
    (hCO₂ : alveolarVentilation 0.5 0.1 10 * PACO₂ = 0.2 * (747 - 47)) :
    PAO₂ = 98 ∧ (0.2 : ℝ) * (747 - 47) - PACO₂ / (0.2 / 0.25) < PAO₂ := by
  have hVA : alveolarVentilation 0.5 0.1 10 = 4 := by norm_num [alveolarVentilation]
  have h := alveolar_gas_equation 0.5 0.1 10 4.05 0.25 0.2 747 47 0.2 PAO₂ PACO₂
    (by norm_num) (by norm_num) (by norm_num) (by rw [hVA]; norm_num) (by norm_num) (by norm_num)
    hO₂ hCO₂ (by rw [hVA]; norm_num)
  dsimp only at h
  have hC : PACO₂ = 35 := by
    rw [hVA] at hCO₂
    linarith
  refine ⟨?_, h.2.2.2 (by norm_num)⟩
  rw [h.2.1, hC]
  norm_num

-- When oxygen uptake equals carbon dioxide output (R = 1), the simplified equation is exact.
example (VT VD f VAI V PB PH₂O F PAO₂ PACO₂ : ℝ) (hF : 0 < F) (hF1 : F < 1)
    (hP : 0 < PB - PH₂O) (hVA : 0 < alveolarVentilation VT VD f) (hV : 0 < V)
    (hO₂ : VAI * F * (PB - PH₂O) - alveolarVentilation VT VD f * PAO₂ = V * (PB - PH₂O))
    (hCO₂ : alveolarVentilation VT VD f * PACO₂ = V * (PB - PH₂O))
    (hvol : VAI = alveolarVentilation VT VD f + V - V) :
    F * (PB - PH₂O) - PACO₂ / (V / V) = PAO₂ := by
  have h := alveolar_gas_equation VT VD f VAI V V PB PH₂O F PAO₂ PACO₂ hF hF1 hP hVA hV hV hO₂
    hCO₂ hvol
  dsimp only at h
  exact h.2.2.1.2 (div_self hV.ne')

end DomainsTest.Biology.Physiology.AlveolarGasEquation
