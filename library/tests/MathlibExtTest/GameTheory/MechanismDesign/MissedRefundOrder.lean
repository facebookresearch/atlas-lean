/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MissedRefundOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.MissedRefundOrder

example : funds 2 [1, 4, 4, 4] true 4 ∧ ¬funds 2 [4, 4, 4, 1] true 4 := by norm_num [funds]
