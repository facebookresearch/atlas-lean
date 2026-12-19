/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MixtureKLSoftMin

open InformationTheory Real

-- A nonsymmetric mixture of two genuinely different output rows.
example := (mixture_kl_soft_min (fun i : Bool => if i then (1 : ℝ) / 4 else 3 / 4)
  (fun i x : Bool => if i = x then 2 / 3 else 1 / 3) (by intro i; cases i <;> norm_num)
  (by norm_num) (by intro i x; split <;> norm_num) (by intro i; cases i <;> norm_num)).2.2
