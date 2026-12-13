/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NoisyDutyRoster
import Mathlib.Tactic

open MathlibExt.GameTheory.NoisyDutyRoster

example : gain (1 / 4) (5 / 8) (1 / 2) true=0 := by norm_num [gain]
