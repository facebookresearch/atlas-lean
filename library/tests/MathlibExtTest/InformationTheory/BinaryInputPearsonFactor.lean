/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryInputPearsonFactor

open InformationTheory Finset

-- Disjoint rows reveal the input; the sharp contraction factor is one.
example := (binary_input_pearson_factor (fun b : Bool => if b then (1:ℝ) else 0)
  (fun b => if b then 0 else 1) (by intro b; cases b <;> norm_num)
  (by intro b; cases b <;> norm_num) (by norm_num) (by norm_num)
  (b := 1/3) (by constructor <;> norm_num)).2.1 1
