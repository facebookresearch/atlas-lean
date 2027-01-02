/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CrowdedFacilityEntry
import Mathlib.Tactic

open MathlibExt.GameTheory.CrowdedFacilityEntry

example : Stable (fun _ : Bool => 1) (fun k => (k : ℝ)) ({false}:Finset Bool) := by
  constructor <;> intros <;> norm_num
