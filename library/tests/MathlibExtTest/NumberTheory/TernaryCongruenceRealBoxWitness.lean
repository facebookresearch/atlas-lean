/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryCongruenceRealBoxWitness
import Mathlib.Tactic.NormNum

open MetaMathlibExt

example (a b c : ℤ) : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (8 : ℤ) ∣ a*x+b*y+c*z ∧
    |(x : ℝ)| ≤ 2 ∧ |(y : ℝ)| ≤ 2 ∧ |(z : ℝ)| ≤ 2 :=
  ternary_congruence_real_box_witness 8 (by decide) a b c 2 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
