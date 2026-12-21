/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EightEisensteinEigenvalueLatticesAt1155
public meta import MathlibExt.NumberTheory.EightEisensteinEigenvalueLatticesAt1155

open MetaMathlibExt BuzzardOrders

-- `chi` at small arguments. For `u = 0`, `χ` is the empty product and `ψ` uses all four primes:
-- `(2/3)(2/5)(2/7)(2/11) = (-1)(-1)(1)(-1) = -1`; the factor at 3 vanishes at 3.
#guard chi false 0 2 == 1
#guard chi true 0 2 == -1
#guard chi true 0 3 == 0
#guard chi false 2 2 == -1
-- `weight`: one everywhere for the full order, two away from index 0 otherwise.
#guard weight true 5 == 1
#guard weight false 0 == 1
#guard weight false 5 == 2

-- The main theorem gives the eigenvalue vectors at the primes dividing 1155 and at a witness.
example : eigen 3 = h 3 :=
  two_integral_hecke_orders_on_eight_eisenstein_characters_at_level_1155.2.2.2.2.1
example : eigen 11 = h 1 :=
  two_integral_hecke_orders_on_eight_eisenstein_characters_at_level_1155.2.2.2.2.2.2.2
example : eigen (witness 0) = (2 : ℤ) • h 0 :=
  two_integral_hecke_orders_on_eight_eisenstein_characters_at_level_1155.2.2.2.1 0
-- and the index of the order generated away from 1155.
example : (order false).toAddSubgroup.index = 524288 := by
  simpa using two_integral_hecke_orders_on_eight_eisenstein_characters_at_level_1155.2.1 false

#print axioms MetaMathlibExt.two_integral_hecke_orders_on_eight_eisenstein_characters_at_level_1155
