/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PairedEventHighlight
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedEventHighlight

example : loss (1 / 2) (1 / 2) (1 / 4) (1 / 2)<loss (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  norm_num [loss]
