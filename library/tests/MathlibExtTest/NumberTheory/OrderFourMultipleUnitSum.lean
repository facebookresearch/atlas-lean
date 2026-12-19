/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OrderFourMultipleUnitSum

open MathlibExt.NumberTheory Finset

-- Modulo sixteen the unit group is not cyclic, but the order-four elements still cancel.
example : ∑ x ∈ univ.filter (fun x : (ZMod 16)ˣ ↦ orderOf x = 4), (x : ZMod 16) = 0 :=
  sum_units_of_four_dvd_order (by decide) (by decide)

#print axioms orderOf_neg_unit_of_four_dvd
#print axioms sum_units_of_four_dvd_order
