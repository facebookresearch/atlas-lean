/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MakeupQuantityContract
import Mathlib.Tactic

open MathlibExt.GameTheory.MakeupQuantityContract

example : bill (1 / 2) (1 / 2) 4 2 8=7 ∧ bill (1 / 2) (1 / 2) 4 8 2=8 := by norm_num [bill]
