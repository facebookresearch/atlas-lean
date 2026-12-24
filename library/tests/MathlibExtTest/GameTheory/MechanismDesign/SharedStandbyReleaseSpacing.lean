/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharedStandbyReleaseSpacing
import Mathlib.Tactic

open MathlibExt.GameTheory.SharedStandbyReleaseSpacing

example : fill 1 (1 / 2)=3 / 16 := by norm_num [fill]
