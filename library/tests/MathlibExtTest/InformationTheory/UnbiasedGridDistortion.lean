/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnbiasedGridDistortion
import Mathlib.Tactic

open InformationTheory Finset

-- With levels -1, 0 and 2, unbiased rounding of 1/2 costs at least 3/4.
-- Any positive probability on -1 forces strict excess error.
example (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hneg : 0 < w 0) :
    let y : Fin 3 → ℝ := ![-1, 0, 2]
    (∑ i, w i*y i) = 1/2 → 3/4 < ∑ i, w i*(y i-1/2)^2 := by
  intro y mean
  have h := unbiased_grid_distortion y w 0 2 (1/2) (by norm_num) ⟨by norm_num,by norm_num⟩
    (by intro i; fin_cases i <;> norm_num [y]) hw hn mean
  have val : (1/2-(0:ℝ))*(2-1/2) = 3/4 := by norm_num
  rw [←val]; refine lt_of_le_of_ne h.2.1 ?_; intro e
  have bad := (h.2.2.1.mp e.symm) 0 hneg; norm_num [y] at bad
