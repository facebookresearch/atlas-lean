/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ChiSquareMaximalCorrelation

open InformationTheory

-- Positive marginals do not require positive transition rows: a noiseless bit is admissible.
example (c : ℝ) (hc : 0 ≤ c) :=
  chi_square_maximal_correlation (fun _ : Bool => (1:ℝ)/2) (fun x y : Bool => if x=y then 1 else 0)
    (by norm_num) (by norm_num) (by intros; split <;> norm_num) (by simp) c hc
    (by intro y; cases y <;> norm_num)
