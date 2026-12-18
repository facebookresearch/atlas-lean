/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianMixturePearson

open InformationTheory Real
open scoped NNReal

-- Opposite shifts test a genuine two-component mixture and its off-diagonal kernel terms.
example := (gaussian_mixture_pearson (fun _ : Bool => (1:ℝ)/2)
  (fun b => if b then (1:ℝ) else -1) (by norm_num) (by norm_num) 1 (by norm_num)).2
