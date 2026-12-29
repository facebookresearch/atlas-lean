/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.TsodyksMarkramBandpass
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests of the mean-field band-pass threshold

With baseline utilization `1/2` and depression time `1`, facilitation time `4` gives a strict
peak at rate `1/4`. At facilitation time `1`, the threshold is attained exactly.
-/

namespace DomainsTest.Biology.Neuroscience.TsodyksMarkramBandpass

open Domains.Biology.Neuroscience.TsodyksMarkramMeanField
open WantedExt.Biology.TsodyksMarkramBandpassWanted

-- The peak value is 4/7, strictly above the efficacy at every other positive rate.
example (f : ℝ) (hf : 0 < f) (hne : f ≠ 1 / 4) : efficacyMf 1 (1 / 2) 4 1 f < 4 / 7 := by
  have band := (meanField_efficacy_bandpass (1 / 2) 4 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 (by norm_num)
  have hp : fPeak (1 / 2) 4 1 = 1 / 4 := by norm_num [fPeak]
  rw [hp] at band
  calc
    _ < efficacyMf 1 (1 / 2) 4 1 (1 / 4) := band.2.2.2 f hf hne
    _ = 4 / 7 := by norm_num [efficacyMf, uMf, xMf]

-- Equality is on the low-pass side, even at arbitrarily small positive rates.
example (f : ℝ) (hf : 0 < f) : deriv (efficacyMf 1 (1 / 2) 1 1) f < 0 :=
  (meanField_efficacy_bandpass (1 / 2) 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num) f hf

end DomainsTest.Biology.Neuroscience.TsodyksMarkramBandpass
