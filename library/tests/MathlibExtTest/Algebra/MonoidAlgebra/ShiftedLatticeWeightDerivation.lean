/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.MonoidAlgebra.ShiftedLatticeWeightDerivation

open AddMonoidAlgebra

variable (k : Type*) [Field k] [CharZero k] {N : Type*} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N]

example (u : N) (e m : Module.Dual ℤ N) :
    shiftedLatticeWeightDerivation k u e (single m 1) = single (m + e) (m u : k) := by
  simp

example (e m : Module.Dual ℤ N) (r : k) :
    shiftedLatticeWeightDerivation k (0 : N) e (single m r) = 0 := by
  simp

example : shiftedLatticeWeightDerivation ℚ (-2 : ℤ) (-LinearMap.id)
    (single LinearMap.id 3) = single 0 (-6) := by
  norm_num

#print axioms AddMonoidAlgebra.shiftedLatticeWeightDerivation
#print axioms AddMonoidAlgebra.shiftedLatticeWeightDerivation_single
