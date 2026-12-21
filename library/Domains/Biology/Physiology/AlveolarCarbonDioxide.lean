/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.MinuteAlveolarVentilation

/-!
# Alveolar carbon dioxide and alveolar ventilation

The steady-state carbon dioxide balance gives the pressure formula, inverse scaling with
positive ventilation, and doubling of pressure when ventilation is halved.

## Main results

* `WantedExt.Biology.AlveolarCarbonDioxideWanted.alveolar_carbon_dioxide_inverse_proportionality`
  proves these three conclusions for positive alveolar ventilation, nonnegative elimination,
  positive corrected pressure, and the carbon dioxide balance, by division and cancellation.

Source: P. J. Peyton, "A modal definition of ideal alveolar oxygen", Physiological Reports
11(16) (2023), e15787, Appendix 1A, https://doi.org/10.14814/phy2.15787;
open-access text at https://pmc.ncbi.nlm.nih.gov/articles/PMC10447219/.
-/

@[expose] public section

namespace WantedExt.Biology.AlveolarCarbonDioxideWanted

open Domains.Biology.Physiology.MinuteAlveolarVentilation

/-- In steady state, carbon dioxide leaves the lung only through expired alveolar ventilation,
with no carbon dioxide in inspired gas. Alveolar ventilation and the nonnegative carbon dioxide
elimination rate `VCO₂` are measured under the same conditions. The positive corrected pressure
is `PB - PH₂O`, where `PB` is barometric pressure and `PH₂O` is saturated water vapor pressure.

If positive alveolar ventilation satisfies the carbon dioxide balance, the mixed alveolar
partial pressure `PACO₂` equals `(PB - PH₂O) * (VCO₂ / alveolarVentilation VT VD f)`.
At fixed elimination and corrected pressure, scaling ventilation by any `c > 0` divides the
partial pressure by `c`; in particular, halving ventilation doubles the partial pressure.
No clinical units-conversion constant is included because both volumes use the same conditions.

Source: P. J. Peyton, "A modal definition of ideal alveolar oxygen", Physiological Reports
11(16) (2023), e15787, Appendix 1A, https://doi.org/10.14814/phy2.15787;
open-access text at https://pmc.ncbi.nlm.nih.gov/articles/PMC10447219/. -/
public theorem alveolar_carbon_dioxide_inverse_proportionality
    (VT VD f VCO₂ PB PH₂O PACO₂ : ℝ)
    (hVA : 0 < alveolarVentilation VT VD f) (hCO₂ : 0 ≤ VCO₂)
    (hP : 0 < PB - PH₂O)
    (hbalance : alveolarVentilation VT VD f * PACO₂ = VCO₂ * (PB - PH₂O)) :
    PACO₂ = (PB - PH₂O) * (VCO₂ / alveolarVentilation VT VD f) ∧
      (∀ c PACO₂' : ℝ, 0 < c →
        (c * alveolarVentilation VT VD f) * PACO₂' = VCO₂ * (PB - PH₂O) →
        PACO₂' = PACO₂ / c) ∧
      (∀ PACO₂' : ℝ,
        ((1 / 2 : ℝ) * alveolarVentilation VT VD f) * PACO₂' = VCO₂ * (PB - PH₂O) →
        PACO₂' = 2 * PACO₂)
    := by
  have _ := hCO₂
  have _ := hP
  have hscale : ∀ c PACO₂' : ℝ, 0 < c →
      (c * alveolarVentilation VT VD f) * PACO₂' = VCO₂ * (PB - PH₂O) →
      PACO₂' = PACO₂ / c := by
    intro c PACO₂' hc hbalance'
    apply (eq_div_iff hc.ne').2
    apply mul_left_cancel₀ hVA.ne'
    calc
      alveolarVentilation VT VD f * (PACO₂' * c) =
          (c * alveolarVentilation VT VD f) * PACO₂' := by
        rw [mul_comm PACO₂' c, ← mul_assoc, mul_comm (alveolarVentilation VT VD f) c]
      _ = alveolarVentilation VT VD f * PACO₂ := hbalance'.trans hbalance.symm
  refine ⟨?_, hscale, ?_⟩
  · rw [← mul_div_assoc]
    apply (eq_div_iff hVA.ne').2
    simpa only [mul_comm] using hbalance
  · intro PACO₂' hbalance'
    simpa only [div_div_eq_mul_div, div_one, mul_comm] using
      hscale (1 / 2) PACO₂' (div_pos zero_lt_one zero_lt_two) hbalance'

end WantedExt.Biology.AlveolarCarbonDioxideWanted
