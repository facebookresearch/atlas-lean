/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ActSIS

/-! # Checks of actSIS calibration, stationarity and focus classification -/

open Set MathlibExt.Biology.Epidemiology.ActSIS MathlibExt.Biology.Dynamics.PlanarStability

private theorem half_mem : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

private theorem half_response : contactSigmoid (1 / 2) 1 (1 / 2) = 1 / 2 :=
  (contactSigmoid_calibration half_mem one_pos).2.2.1

-- At unit slope and midpoint 1/2, transmission 4 and recovery 1 admit the midpoint.
example : actSISField 4 1 1 (contactSigmoid (1 / 2) 1) ![1 / 2, 1 / 2] = 0 := by
  rw [actSISField_eq_zero_iff (by norm_num) one_ne_zero, half_response]
  norm_num

-- A stationary prevalence alone is not enough when the filter is out of equilibrium.
example : actSISField 4 1 1 (contactSigmoid (1 / 2) 1) ![0, 1] ≠ 0 := by
  rw [Ne, actSISField_eq_zero_iff (by norm_num) one_ne_zero]
  norm_num

-- At the threshold, the averters have no interior root.
example : ¬ ∃ x ∈ Ioo (0 : ℝ) 1, (1 - contactSigmoid (1 / 2) 1 x) * (1 - x) = 1 := by
  simpa using (averter_endemic_threshold half_mem one_pos one_pos one_pos).1

-- At the midpoint the complementary response gives a focus when a = c = 1.
example :
    let J := endemicJacobian 4 1 1 (fun x => 1 - contactSigmoid (1 / 2) 1 x) (1 / 2)
    linearType J.trace J.det = .stableFocus := by
  apply (averter_endemic_stability half_mem one_pos (by norm_num : (0 : ℝ) < 4) one_pos one_pos
    half_mem (by rw [half_response]; norm_num)).2.mpr
  rw [(hasDerivAt_contactSigmoid half_mem half_mem 1).deriv, half_response]
  norm_num
