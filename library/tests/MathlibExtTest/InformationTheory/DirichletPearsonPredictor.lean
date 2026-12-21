/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DirichletPearsonPredictor

open InformationTheory ProbabilityTheory Real MeasureTheory Finset

-- A uniform prior and counts (1,2) produce posterior shapes two and three.
example := by
  have h := dirichlet_pearson_predictor 1 (fun _ => 1) (![1,2] : Fin 2 → ℕ) (by norm_num)
  have val := h.2.1
  norm_num [Fin.sum_univ_succ] at val
  exact val
