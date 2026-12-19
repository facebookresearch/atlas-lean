/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DeliveryCollateralWindow
import Mathlib.Tactic

open MathlibExt.GameTheory.DeliveryCollateralWindow

example : protectedStates (fun i : Fin 3 => (i.val : ℝ)) 1 0 1 = {1, 2} := by
  ext i; fin_cases i <;> norm_num [protectedStates]
