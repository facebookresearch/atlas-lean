/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ComplementaryDeductibleVariance
import Mathlib.Tactic

open Set Real MeasureTheory InformationTheory

-- At q=5/8 the only minimizing coverage heights are one quarter and three quarters.
example (x y : ℝ) (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    let E := fun (j : ℕ) (x : ℝ) => ∫ u in (0:ℝ)..1,(max 0 (u-(1-x)))^j
    let V := fun x y : ℝ => E 2 x-(E 1 x)^2+(E 2 y-(E 1 y)^2)
    E 1 x+E 1 y=(5/8)/2 → V x y=V (1/4) (3/4) →
      (x=1/4 ∧ y=3/4) ∨ (x=3/4 ∧ y=1/4) := by
  intro E V cost equal
  have h := (complementary_deductible_variance (5/8) (by constructor <;> norm_num)).2.2.2.2
    x hx y hy cost
  have root : sqrt (2*(5/8:ℝ)-1)=1/2 := by norm_num [Real.sqrt_div]
  have e := h.2.2
  rw [root,show (1-1/2)/2=(1/4:ℝ) by norm_num,show (1+1/2)/2=(3/4:ℝ) by norm_num] at e
  exact e.mp equal
