/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeSquareFixedSubgroup

#print axioms MetaMathlibExt.prime_square_fixed_subgroup_exact_sequence

example : ¬ Function.Surjective (fun x : {x // ∀ g, MetaMathlibExt.primeSquareAction 2 g x = x} ↦
    MetaMathlibExt.primeSquareReduction 2 x.val) :=
  (MetaMathlibExt.prime_square_fixed_subgroup_exact_sequence 2).2.2.2.2.2.2
