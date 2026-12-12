/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionZModProd

open WeierstrassCurve

#check @WeierstrassCurve.nonempty_zmod_prod_addEquiv_torsionBy

/-- Over an algebraically closed field of characteristic zero, the `6`-torsion of an elliptic
curve is `ℤ/6 × ℤ/6`. -/
example {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nonempty (ZMod 6 × ZMod 6 ≃+ Submodule.torsionBy ℤ (Affine.baseChange W K).Point 6) :=
  nonempty_zmod_prod_addEquiv_torsionBy (K := K) W (n := 6) (by norm_num)
