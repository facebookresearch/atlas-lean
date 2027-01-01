/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.IdleItemUnderwriting
import Mathlib.Tactic

open MathlibExt.GameTheory.IdleItemUnderwriting

example : support 6 5 5 3 3 2 := by norm_num [support]
