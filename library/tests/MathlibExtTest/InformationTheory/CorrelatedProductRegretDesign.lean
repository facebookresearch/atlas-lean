/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CorrelatedProductRegretDesign
import Mathlib.Tactic

open InformationTheory

-- Over mean products from 1/2 to 2 the unique robust correlation is -11/12.
example (c : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 1) :
    let Q := fun r m : ℝ => r^2+2*m*r
    let D := fun r m : ℝ => Q r m-Q (-min m 1) m
    max (D c (1/2)) (D c 2)=25/144 ↔ c= -(11/12) := by
  intro Q D
  have h := correlated_product_regret_design (1/2) 2 (by constructor <;> norm_num) (by norm_num)
  have e := (h.2.2.2.2.1 c hc).2
  rw [h.2.2.2.1] at e
  norm_num [Q,D] at e ⊢
  exact ⟨fun z => e.mp z.symm,fun z => (e.mpr z).symm⟩
