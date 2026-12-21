/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MismatchedSourceLengths

open InformationTheory Finset Real

-- The design favors symbol zero, but the actual source always emits symbol one.
example := by
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let q : Fin 2 → ℝ := ![0, 1]
  have h := mismatched_source_lengths p q (by intro i; fin_cases i <;> norm_num [p])
    (by intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [p] at *)
    (by norm_num [p, Fin.sum_univ_succ]) (by intro i; fin_cases i <;> norm_num [q])
    (by norm_num [q, Fin.sum_univ_succ])
  exact h
