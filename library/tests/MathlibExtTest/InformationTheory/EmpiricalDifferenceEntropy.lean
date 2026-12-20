/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalDifferenceEntropy
import Mathlib.Data.ZMod.Basic

open InformationTheory

-- Modulo five, adding three at both positions is invisible to the entropy pseudometric.
example := by
  let x : Fin 2 → ZMod 5 := ![1,2]
  let y : Fin 2 → ZMod 5 := ![3,4]
  have h := ((empirical_difference_entropy (G := ZMod 5) 2 (by decide)).1 x y).2.2
  exact h.mpr ⟨3, by intro i; fin_cases i <;> decide⟩
