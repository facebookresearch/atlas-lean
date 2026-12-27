/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Domains.Biology.Physiology.BodyMassIndex

/-!
# Tests of the body mass index

Sample values of the metric and the US-units formulas, and of the unit conversion factors.
-/

namespace DomainsTest.Biology.Physiology.BodyMassIndex

open Domains.Biology.BodyMassIndex

example : bodyMassIndex 80 2 = 20 := by
  unfold bodyMassIndex
  norm_num

example : bodyMassIndexUS 140 70 = 140 / 70 ^ 2 * 703 := rfl

example : metersPerInch = 0.0254 := rfl

example : kilogramsPerPound = 0.4535924 := rfl

end DomainsTest.Biology.Physiology.BodyMassIndex
