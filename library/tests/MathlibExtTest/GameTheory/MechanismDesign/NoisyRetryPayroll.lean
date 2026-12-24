/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NoisyRetryPayroll
import Mathlib.Tactic

open MathlibExt.GameTheory.NoisyRetryPayroll

example : value (11 / 20) (5 / 4) 0 (1 / 16) (1 / 2) (1 / 2)=5 / 16 := by norm_num [value]
