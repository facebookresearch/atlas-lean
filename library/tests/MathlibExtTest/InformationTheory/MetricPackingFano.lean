/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MetricPackingFano

open InformationTheory Real

-- Two separated reals, but the observation carries no information about which was drawn.
example := metric_packing_fano (J := Bool) (Y := Unit) (by decide)
  (fun b => if b then (0:ℝ) else 2) (ε := 2) (by norm_num)
  (by intro i j h; cases i <;> cases j <;> simp_all [Real.dist_eq])
  (fun _ _ => 1) (by norm_num) (by simp) (fun _ => 1)
