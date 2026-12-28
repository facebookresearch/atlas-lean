/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeMinusculeQuotientsOfTotalOrderSixtyFour
meta import MathlibExt.NumberTheory.ThreeMinusculeQuotientsOfTotalOrderSixtyFour

#print axioms MetaMathlibExt.three_minuscule_hecke_factors_on_quotients_of_order_sixty_four

open MetaMathlibExt.GrossFlags

-- In the cyclic group of order 64 (type 8), 1 + 63 = 0 and 2 + 2 = 4.
#guard add 8 1 63 = 0
#guard twice 8 2 = 4
-- In type 0, exponents (1,1,1,3): the lowest digit is taken modulo 2, so 1 + 1 = 0.
#guard add 0 1 1 = 0
#guard add 0 8 8 = 16
-- The cyclic type 8 has seven subgroups, of orders 1, 2, ..., 64, all distinct.
#guard num 8 = 7
#guard (Finset.univ.image (S 8)).card = 7
#guard (Finset.univ.image (fun i : I 8 => (S 8 i).card)) = {1, 2, 4, 8, 16, 32, 64}
-- In type 0 exactly one subgroup in the table is trivial.
#guard (Finset.univ.filter (fun i : I 0 => S 0 i = {0})).card = 1
