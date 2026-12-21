/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.VariationalBernoulliDiscriminator

open InformationTheory

-- Opposite point masses permit the exact boundary predictions zero and one.
example := variational_bernoulli_discriminator (fun x : Bool => if x then 1 else 0)
  (fun x : Bool => if x then 0 else 1) (by intro x; cases x <;> norm_num)
  (by intro x; cases x <;> norm_num) (by norm_num) (by norm_num)
