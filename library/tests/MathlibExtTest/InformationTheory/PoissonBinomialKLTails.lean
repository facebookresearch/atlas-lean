/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PoissonBinomialKLTails

open InformationTheory Finset

-- The average bias is one half even when the two success probabilities differ.
example := (poisson_binomial_kl_tails (n := 2) (by decide)
  (fun i => if i=0 then (1:ℝ)/4 else 3/4) (by intro i; split <;> constructor <;> norm_num)
  (p := 1/2) (u := 1/4) (by constructor <;> norm_num) (by constructor <;> norm_num)
  (by norm_num [Fin.sum_univ_two])).2 (by norm_num)
