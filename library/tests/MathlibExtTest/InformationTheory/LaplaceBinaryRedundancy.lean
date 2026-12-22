/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LaplaceBinaryRedundancy

open InformationTheory

-- A history of length two with one of each symbol gives next-one probability one half.
example : (1 / (((3:ℝ)+1)*Nat.choose 3 2)) / (1 / (((2:ℝ)+1)*Nat.choose 2 1)) = 1/2 := by
  have h := (laplace_binary_redundancy 2).1 1 (by decide)
  convert h.1 using 1; norm_num
