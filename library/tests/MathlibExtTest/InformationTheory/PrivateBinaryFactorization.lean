/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateBinaryFactorization
import Mathlib.Tactic

open Finset InformationTheory

-- The shared third symbol prevents saturation even though the first two
-- likelihood ratios are extremal. The postprocessing still exists uniquely.
example : let p : Fin 3 → ℝ := ![1/2,1/4,1/4]
    let q : Fin 3 → ℝ := ![1/4,1/2,1/4]
    (∑ i, |p i-q i|)/2 < 1/3 := by
  intro p q
  have h := private_binary_factorization p q 2 (by norm_num) (by norm_num [p,Fin.sum_univ_three])
    (by norm_num [q,Fin.sum_univ_three])
  have cert := h.2 (by intro i; fin_cases i <;> norm_num [p,q])
  have v : ((2:ℝ)-1)/(2+1) = 1/3 := by norm_num
  rw [←v]; refine lt_of_le_of_ne cert.1 ?_; intro eq
  have bad := cert.2.mp eq 2; norm_num [p,q] at bad
