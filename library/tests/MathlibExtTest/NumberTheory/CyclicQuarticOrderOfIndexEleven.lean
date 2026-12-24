/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicQuarticOrderOfIndexEleven

open NumberField MetaMathlibExt

example {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {5} ℚ K]
    {ζ : K} (h : IsPrimitiveRoot ζ 5) :
    (Algebra.adjoin ℤ {h.toInteger^2-h.toInteger}).toSubring.toAddSubgroup.index = 11 :=
  (the_two_primes_glued_by_the_cyclic_quartic_order_of_index_eleven ζ h).2.2.1
