/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.SubgroupsOfPrimePowerTorsion

open WeierstrassCurve

#check @WeierstrassCurve.natCard_addSubgroup_eq_sigma_one

/-- Over an algebraically closed field of characteristic zero, an elliptic curve has
`1 + 2 + 4 = 7` subgroups of order `4`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = 2 ^ 2} = 7 := by
  rw [natCard_addSubgroup_eq_sigma_one W Nat.prime_two (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  decide

/-- ... and `1 + 3 + 9 + 27 = 40` subgroups of order `27`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {H : AddSubgroup (Affine.baseChange W K).Point // Nat.card H = 3 ^ 3} = 40 := by
  rw [natCard_addSubgroup_eq_sigma_one W Nat.prime_three (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  decide
