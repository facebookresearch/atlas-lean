/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EndogenousBrierEvent
import Mathlib.Tactic

open MathlibExt.GameTheory.EndogenousBrierEvent

example : loss (1 / 2) 2 0 0 = loss (1 / 2) 2 (1 / 2) (1 / 2) := by norm_num [loss]
