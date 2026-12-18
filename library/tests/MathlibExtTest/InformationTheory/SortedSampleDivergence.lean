/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SortedSampleDivergence

open InformationTheory Real

-- Sorting a pair of binary observations, including ties, keeps twice the single-draw KL.
example := (sorted_sample_divergence (fun x : Fin 2 => if x = 0 then (1 : ℝ) else 0)
  (fun _ : Fin 2 => (1 : ℝ) / 2) (by intro x; split <;> norm_num) (by norm_num)
  (by norm_num [Fin.sum_univ_succ]) (by norm_num [Fin.sum_univ_succ]) 2).2.2.2
