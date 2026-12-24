/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ScalarConstellationSpacing
import Mathlib.Tactic

open Finset InformationTheory

-- The most likely level carries half the mass. Centering the nonuniformly spaced
-- template 0,1,3 gives -1,0,2 rather than the midrange-centered constellation.
example : let p : Fin 3 → ℝ := ![1/2,1/4,1/4]
    let y : Fin 3 → ℝ := ![0,1,3]
    let P := fun x : Fin 3 → ℝ => ∑ i,p i*(x i)^2
    let ok := fun x : Fin 3 → ℝ => ∀ i j,i ≤ j → y j-y i ≤ x j-x i
    IsLeast {v | ∃ x,ok x ∧ P x=v} (3/2) := by
  intro p y P ok
  have h := (scalar_constellation_spacing p y (by intro i; fin_cases i <;> norm_num [p])
    (by norm_num [p,Fin.sum_univ_three])
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [y] at *)).1
  convert h using 1; norm_num [p,y,Fin.sum_univ_three]
