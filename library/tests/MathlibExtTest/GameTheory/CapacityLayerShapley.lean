/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CapacityLayerShapley
import Mathlib.Tactic

open MathlibExt.GameTheory.CapacityLayerShapley MathlibExt.GameTheory.ShapleyValue

example : shapleyFormula (layer (Finset.univ : Finset Bool) 2) true = 1 := by
  rw [charge _ (by simp)]; norm_num
