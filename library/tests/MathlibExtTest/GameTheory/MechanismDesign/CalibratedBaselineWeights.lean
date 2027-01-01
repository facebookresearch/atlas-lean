/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CalibratedBaselineWeights
import Mathlib.Tactic

open MathlibExt.GameTheory.CalibratedBaselineWeights

example : inflation (fun _ : Unit => 4) (fun _ => 1)=1 / 4 := by norm_num [inflation]
