/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.AlveolarCarbonDioxide
import Mathlib.Tactic.NormNum

/-!
# Tests for alveolar carbon dioxide inverse proportionality

Concrete positive ventilation and elimination exercise the pressure formula, scaling by four,
and halving ventilation in
`WantedExt.Biology.AlveolarCarbonDioxideWanted.alveolar_carbon_dioxide_inverse_proportionality`.

Source: P. J. Peyton, "A modal definition of ideal alveolar oxygen", Physiological Reports
11(16) (2023), e15787, Appendix 1A, https://doi.org/10.14814/phy2.15787;
open-access text at https://pmc.ncbi.nlm.nih.gov/articles/PMC10447219/.
-/

namespace DomainsTest.Biology.Physiology.AlveolarCarbonDioxide

open Domains.Biology.Physiology.MinuteAlveolarVentilation
open WantedExt.Biology.AlveolarCarbonDioxideWanted

example : (25 : ℝ) = (103 - 3) * (2 / alveolarVentilation 5 1 2) := by
  exact (alveolar_carbon_dioxide_inverse_proportionality 5 1 2 2 103 3 25
    (by norm_num [alveolarVentilation]) (by norm_num) (by norm_num)
    (by norm_num [alveolarVentilation])).1

example (PACO₂' : ℝ)
    (hbalance : (4 * alveolarVentilation 5 1 2) * PACO₂' = 2 * (103 - 3)) :
    PACO₂' = 25 / 4 := by
  exact (alveolar_carbon_dioxide_inverse_proportionality 5 1 2 2 103 3 25
    (by norm_num [alveolarVentilation]) (by norm_num) (by norm_num)
    (by norm_num [alveolarVentilation])).2.1 4 PACO₂' (by norm_num) hbalance

example : (4 * alveolarVentilation 5 1 2) * (25 / 4) = 2 * (103 - 3) := by
  norm_num [alveolarVentilation]

example (PACO₂' : ℝ)
    (hbalance : ((1 / 2 : ℝ) * alveolarVentilation 5 1 2) * PACO₂' = 2 * (103 - 3)) :
    PACO₂' = 50 := by
  have h := (alveolar_carbon_dioxide_inverse_proportionality 5 1 2 2 103 3 25
    (by norm_num [alveolarVentilation]) (by norm_num) (by norm_num)
    (by norm_num [alveolarVentilation])).2.2 PACO₂' hbalance
  exact h.trans (by norm_num)

example : ((1 / 2 : ℝ) * alveolarVentilation 5 1 2) * 50 = 2 * (103 - 3) := by
  norm_num [alveolarVentilation]

end DomainsTest.Biology.Physiology.AlveolarCarbonDioxide
