/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ManagedLaneRetiming
import Mathlib.Tactic

open MathlibExt.GameTheory.ManagedLaneRetiming

example : toll 2 8 (1 / 2) (1 / 4) (1 / 2) 1 - toll 2 8 (1 / 2) (1 / 4) (1 / 2) 0=6 := by
  norm_num [toll]
