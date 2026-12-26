/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TwoPlantStartupUplift
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoPlantStartupUplift

example : expense (1 / 2) + expense (1 / 2)=5 / 2 := by norm_num [expense]
