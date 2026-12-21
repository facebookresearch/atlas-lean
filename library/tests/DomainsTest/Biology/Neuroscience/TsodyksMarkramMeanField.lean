/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.TsodyksMarkramMeanField

/-!
# Tests of the mean-field Tsodyks–Markram steady state

At rate `0` the release probability is the baseline utilization, all resources are available,
and the per-spike efficacy is `A * U`.
-/

namespace DomainsTest.Biology.Neuroscience.TsodyksMarkramMeanField

open Domains.Biology.Neuroscience.TsodyksMarkramMeanField

example (U τF : ℝ) : uMf U τF 0 = U := by
  simp [uMf]

example (U τF τD : ℝ) : xMf U τF τD 0 = 1 := by
  simp [xMf]

example (A U τF τD : ℝ) : efficacyMf A U τF τD 0 = A * U := by
  simp [efficacyMf, uMf, xMf]

end DomainsTest.Biology.Neuroscience.TsodyksMarkramMeanField
