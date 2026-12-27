/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.J2SecularRates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for first-order quadrupole rates and the critical divisor
-/

open Real PhyslibExt.EarthScience.J2
open WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

namespace PhyslibExtTest.EarthScience.J2

-- The polar example has n = 2, R/p = 1 and η = 4/5. It tests the sign of the
-- pericenter rate and the eccentricity factor in the mean-anomaly rate.
example (ω : ℝ) :
    j2NodeRate 4 (1 / 10) (16 / 25) 1 (3 / 5) (π / 2) ω = 0 ∧
    j2PericenterRate 4 (1 / 10) (16 / 25) 1 (3 / 5) (π / 2) ω = -(3 / 20) ∧
    j2MeanAnomalyRate 4 (1 / 10) (16 / 25) 1 (3 / 5) (π / 2) ω = 47 / 25 := by
  have h := brouwer_kozai_j2_critical_inclination 4 (1 / 10) (16 / 25) 1 (3 / 5) (π / 2) ω
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) pi_div_two_pos
    (half_lt_self pi_pos)
  have hn : √((4 : ℝ) / 1 ^ 3) = 2 := by
    rw [show (4 : ℝ) / 1 ^ 3 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hη : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [h.2.1, h.2.2.1, h.2.2.2.1, cos_pi_div_two, hn, hη]
  norm_num

-- Vanishing oblateness freezes the apsidal and nodal angles for all inclinations.
example (i ω : ℝ) (hi : 0 < i) (hip : i < π) :
    j2NodeRate 1 0 1 1 (1 / 2) i ω = 0 ∧
    j2PericenterRate 1 0 1 1 (1 / 2) i ω = 0 ∧
    j2MeanAnomalyRate 1 0 1 1 (1 / 2) i ω = 1 := by
  have h := brouwer_kozai_j2_critical_inclination 1 0 1 1 (1 / 2) i ω zero_lt_one
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) hi hip
  rw [h.2.1, h.2.2.1, h.2.2.2.1]
  simp

-- At either critical inclination, the forcing harmonic still has a nonzero amplitude.
example (i : ℝ) (hi : cos i ^ 2 = 1 / 5) :
    ¬ (∃ S : ℝ → ℝ, ∀ g : ℝ, ∃ v : ℝ,
      HasDerivAt S v g ∧ -(9 / 320) * cos (2 * g) = 0) := by
  have h := brouwer_elimination_iff 1 2 1 2 1 i zero_lt_one (by norm_num) zero_lt_one
    zero_lt_one (by norm_num)
  have h₄ : cos i ^ 4 = 1 / 25 := by
    rw [show cos i ^ 4 = (cos i ^ 2) ^ 2 by ring, hi]
    norm_num
  have hn := mt h.mp (not_not.mpr hi)
  norm_num [hi, h₄] at hn ⊢
  exact hn

end PhyslibExtTest.EarthScience.J2
