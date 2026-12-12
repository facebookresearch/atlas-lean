/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeTapCumulantReflection
import Mathlib.Tactic

open InformationTheory Finset

-- Taps (1,2,1) and (1,-3,1) and the same nonzero innovation third cumulant give
-- the same four ordered readings: this is an exact, not approximate, alias.
example : let a := fun (u : ℝ) (i : ℕ) =>
      if i=0 then (1:ℝ) else if i=1 then u else if i=2 then 1 else 0
    let X := fun u (j : ℕ) => 3*∑ i∈range 3,(a u i)^2*a u (i+j)
    let Y := fun u (j : ℕ) => 3*∑ i∈range 3,a u i*(a u (i+j))^2
    X 2 1=X (-3) 1 ∧ Y 2 1=Y (-3) 1 ∧ X 2 2=X (-3) 2 ∧ Y 2 2=Y (-3) 2 := by
  intro a X Y
  apply (three_tap_cumulant_reflection 2 1 3 (-3) 1 3 (by norm_num) (by norm_num)).mpr
  norm_num
