/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SkewDivergenceGenerators
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open InformationTheory Real Set

-- The half-mixture between two unequal positive binary laws, with KL generator.
example := skew_divergence_generators (fun x : Bool => if x then (1:ℝ)/4 else 3/4)
  (fun _ => (1:ℝ)/2) (by intro x; cases x <;> norm_num) (by norm_num) (fun x => x*log x)
  (convexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi _)) (by simp)
  (t := 1/2) (by constructor <;> norm_num)
