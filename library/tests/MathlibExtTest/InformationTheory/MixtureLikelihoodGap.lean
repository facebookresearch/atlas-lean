/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MixtureLikelihoodGap

open InformationTheory

-- One component can have zero prior weight without invalidating the certificate.
example := mixture_likelihood_gap (X := Bool) (J := Bool) (fun _ => (1:ℝ)/2)
  (fun j x => if j=x then 2/3 else 1/3) (by norm_num) (by norm_num)
  (by intros; split <;> norm_num) (by intro j; cases j <;> norm_num)
  (fun j => if j then 1 else 0) (by intro j; cases j <;> norm_num) (by norm_num)
