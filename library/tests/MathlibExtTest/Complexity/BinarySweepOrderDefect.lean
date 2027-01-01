/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinarySweepOrderDefect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set

example :
    let X := fun (s : ℝ × ℝ × ℝ) => (1/4+(3/4-1/4)*s.2.1,s.2.1,3/4*s.2.1)
    let Y := fun (s : ℝ × ℝ × ℝ) => (s.1,1/2+(1/2-1/2)*s.1,1/2*s.1)
    ¬∃ s,X s=s ∧ Y s=s := by
  intro X Y; have thm := binary_sweep_order_defect (1/4) (3/4) (1/2) (1/2)
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
  intro h; have eq := thm.2.2.2.2.2.2.1.mpr h
  norm_num at eq
