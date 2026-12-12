/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedSpinLoopSigns
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let Z := fun t s r : ℝ => (1+s*(1/2)*t^3)*(1+r*t^4)
    Z (1/2) 1 (-1)=Z (1/2) (-1) 1 ∧ Z (1/3) 1 (-1)≠Z (1/3) (-1) 1 := by
  intro Z
  have criterion t (p : 0<t) (h : (1/2:ℝ)*t^3<1) (k : t^4<1) :
      Z t 1 (-1)=Z t (-1) 1 ↔ t=1/2 := by
    have u := shared_spin_loop_signs (1/2) 1 1 1 1 1 1 t p
    have v := u.2 (by norm_num) (by norm_num) (by simpa using h) (by simpa using k)
      1 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [u.1,u.1] at v; simpa [Z,show (1:ℝ)≠ -1 by norm_num] using v
  exact ⟨(criterion _ (by norm_num) (by norm_num) (by norm_num)).mpr rfl,
    fun h => (by norm_num : (1/3:ℝ)≠1/2) ((criterion _ (by norm_num) (by norm_num) (by norm_num)).mp h)⟩
