/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SunsetShareSale
import Mathlib.Tactic

open MathlibExt.GameTheory.SunsetShareSale

example : lead 4 10 1 8 2 1 = 15 := by norm_num [lead]
