/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GrovesBudgetOscillation
import Mathlib.Tactic

open MathlibExt.GameTheory.GrovesBudgetOscillation

-- For two first-price levels 0 and 4, and two second-price levels 1 and 3, the mixed gap is 2.
example : let R := fun i b : Bool => min (if i then (4 : ℝ) else 0) (if b then 3 else 1)
    ((R true true - R true false) - (R false true - R false false)) / 4 = 1 / 2 := by norm_num
