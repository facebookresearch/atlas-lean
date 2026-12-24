/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ImportancePairCopySwitch
import Mathlib.Tactic

open InformationTheory Set

-- With target 1/8, proposals 1/44 and 1/11 lie on opposite sides of the switch at 1/22.
example : let u:=fun q : ℝ => (1/8)*(1-q)/((1/8)*(1-q)+(1-1/8)*q)
    let R:=fun q a : ℝ => a*(1-1/8)^2+(1-2*q+a)*(1/8)^2+2*(q-a)*(u q-1/8)^2
    (∀ a∈Icc (0:ℝ) (1/44),R (1/44) (1/44)≤R (1/44) a) ∧
      (∀ a∈Icc (0:ℝ) (1/11),R (1/11) 0≤R (1/11) a) := by
  intro u R; have h:=importance_pair_copy_switch (1/8) (by constructor <;> norm_num)
  have z : Real.sqrt ((1/8:ℝ)^2-1/8+1/2)=5/8 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have small:=(h.2 (1/44) (by constructor <;> norm_num)).2 (1/44) (by constructor <;> norm_num)
  have large:=(h.2 (1/11) (by constructor <;> norm_num)).2 0 (by constructor <;> norm_num)
  exact ⟨small.mpr (by rw [z]; norm_num),large.mpr (by rw [z]; norm_num)⟩
