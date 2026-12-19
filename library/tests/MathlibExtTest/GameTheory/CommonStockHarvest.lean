/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CommonStockHarvest
import Mathlib.Tactic

open MathlibExt.GameTheory.CommonStockHarvest

example : utility 2 1 1=0 := by simp [utility]
