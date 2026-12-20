/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoBreakRingCouplingCertificate
import Mathlib.Tactic

/-! # Two extremal breaks for robust local coupling on a ring

The local coupling constraints and the robust break certificate are defined and proved here. -/

namespace TwoBreakRingCouplingCertificateTest
open MathlibExt.Probability.TwoBreakRingCouplingCertificate

example : fits 3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
  norm_num [fits]

end TwoBreakRingCouplingCertificateTest
