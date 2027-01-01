/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MixtureFitGap

open InformationTheory Finset Real

-- Two symmetric components, mixed equally, fit a fair bit exactly.
example := (mixture_fit_gap (fun _ : Bool => (1 : ℝ) / 2)
  (fun j x : Bool => if x = j then (3 : ℝ) / 4 else 1 / 4) (by norm_num) (by norm_num)
  (by intro j x; split <;> norm_num) (by intro j; cases j <;> norm_num)
  (fun _ => (1 : ℝ) / 2) (by norm_num) (by norm_num)).2.2
