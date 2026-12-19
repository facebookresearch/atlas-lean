/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.InvolutionResidueSum

open MathlibExt.NumberTheory Finset

-- The nonidentity square roots here are 3, 5, 7; their sum is 7, i.e. minus one.
example : ∑ x ∈ univ.filter (fun x : (ZMod 8)ˣ ↦ orderOf x = 2), (x : ZMod 8) = 7 := by
  rw [sum_units_order_two 8 (by decide)]; decide

#print axioms sum_units_order_two
