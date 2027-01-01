/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryTiltHellingerCenter
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Parametrize by the original multiplicative tilt r, rather than its symmetric
-- coordinate. Both directions give probability laws, with the claimed affinity.
open Real in
example (r : ℝ) (pr : 0 < r) :
    let x := (r+r⁻¹)/2; let e := (r-r⁻¹)/2; let c := sqrt 22
    let z := sqrt (4*x^2+20)
    e^2=x^2-1 ∧ (r/z)^2+(c/z)^2+(r⁻¹/z)^2=1 ∧
      (sqrt 22/sqrt 60)^2=11/30 ∧ (4/sqrt 60)^2=4/15 := by
  intro x e c z; have s : 0<z := sqrt_pos.mpr (by positivity)
  have zz : z^2=4*x^2+20 := sq_sqrt (by positivity)
  have cc : c^2=22 := sq_sqrt (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [x,e]; field_simp; ring
  · rw [div_pow,div_pow,div_pow,←add_div,←add_div,div_eq_one_iff_eq (sq_pos_of_pos s).ne',cc,zz]
    dsimp only [x]; field_simp; ring
  · rw [div_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]; norm_num
  · rw [div_pow,sq_sqrt (by norm_num)]; norm_num
