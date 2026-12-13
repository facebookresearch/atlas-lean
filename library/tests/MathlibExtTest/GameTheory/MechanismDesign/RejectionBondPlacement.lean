/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RejectionBondPlacement
import Mathlib.Tactic

open MathlibExt.GameTheory.RejectionBondPlacement

example : award 2 4 10 2 = 4 := by norm_num [award]
