/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastGeneratorsAtDiscriminant1141

#print axioms MetaMathlibExt.least_coefficient_generators_for_the_small_primes_at_discriminant_1141

open MetaMathlibExt MetaMathlibExt.LeidenGenerators

example : primes 5 = 13 := by decide
example : p 4 = 7 ∧ r 4 = 4 := by decide
example : yMin 4 = 2797 ∧ xMin true 4 = 45841 ∧ xMin false 4 = -48638 := by decide
example : (elem 3 4).re = 3 ∧ (elem 3 4).im = 4 := by decide

-- The theorem at the pair (13, 4): the generator -17 + α has norm -13.
example : (elem (xMin false 5) (yMin 5)).norm = -p 5 :=
  (least_coefficient_generators_for_the_small_primes_at_discriminant_1141.2.1 5 false).2
