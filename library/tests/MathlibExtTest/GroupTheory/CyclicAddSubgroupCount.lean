/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicAddSubgroupCount

#check @AddSubgroup.natCard_isAddCyclic_mul_totient
#check @natCard_addOrderOf_eq_prime_pow_succ

/-- Given that the `4`-torsion of `ℤ/4` has `4` elements and its `2`-torsion has `2`, the theorem
gives `4 - 2 = 2` elements of order `4`. -/
example (h4 : Nat.card (Submodule.torsionBy ℤ (ZMod 4) ((2 ^ 2 : ℕ) : ℤ)) = 4)
    (h2 : Nat.card (Submodule.torsionBy ℤ (ZMod 4) ((2 ^ 1 : ℕ) : ℤ)) = 2) :
    Nat.card {g : ZMod 4 // addOrderOf g = 2 ^ (1 + 1)} = 2 := by
  rw [natCard_addOrderOf_eq_prime_pow_succ Nat.prime_two 1]
  rw [h4, h2]

/-- In `ℤ/6`, the cyclic subgroups of order `6`, times `φ(6) = 2`, are the two elements of order
`6`. -/
example : Nat.card {H : AddSubgroup (ZMod 6) // IsAddCyclic H ∧ Nat.card H = 6} * Nat.totient 6 =
    Nat.card {g : ZMod 6 // addOrderOf g = 6} :=
  AddSubgroup.natCard_isAddCyclic_mul_totient (by norm_num)
