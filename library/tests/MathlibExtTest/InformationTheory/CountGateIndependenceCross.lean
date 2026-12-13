/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CountGateIndependenceCross
import Mathlib.Tactic

open InformationTheory

-- Relative retention weights 3,1,3,1,3 are all positive and hide dependence on both lines.
example (z w : ℝ) (zp : 0 < z) (wp : 0 < w) :
    let f := fun z w : ℝ => 3+(z+w)+3*z*w
    let g := fun z w : ℝ => 1+3*(z+w)+z*w
    f z w*f z w-(g z w)^2=0 ↔ z=1 ∨ w=1 := by
  intro f g
  have h := count_gate_independence_cross 3 1 3 1 3 1 2 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) z zp w wp
  have no : ¬∃ r>(0:ℝ),1=3*r ∧ 3=1*r ∧ 1=3*r ∧ 3=1*r := by
    rintro ⟨r,_,a,b,_,_⟩; linarith only [a,b]
  rw [or_iff_right no] at h; convert h using 1; dsimp [f,g]; ring_nf
