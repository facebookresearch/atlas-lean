/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PowerFloorIdentification
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s u : ℝ) (ps : 0<s) (pu : 0<u) :
    let p : Fin 3 → ℝ := ![1,2,3]; let Z := ∑ i,(p i)^s
    (∀ i,(1-u)/3+u*(p i)^s/Z=(1/6:ℝ)+(p i)^2/28) → s=2 ∧ u=1/2 := by
  intro p Z data
  have z := power_floor_identification p (by intro i; fin_cases i <;> norm_num [p])
    0 1 2 (by norm_num [p]) (by norm_num [p]) s 2 u (1/2) ps (by norm_num) pu (by norm_num)
  apply z.mp
  have sum : (∑ i,(p i)^2)=14 := by norm_num [p,Fin.sum_univ_succ]
  simp only [Fintype.card_fin,Nat.cast_ofNat,Real.rpow_two,sum]
  constructor
  · convert data 0 using 1; ring
  constructor
  · convert data 1 using 1; ring
  · convert data 2 using 1; ring
