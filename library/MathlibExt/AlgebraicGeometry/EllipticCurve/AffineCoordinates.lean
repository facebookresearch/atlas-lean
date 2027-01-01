/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section
namespace Cslib.Crypto.PublicKey.EllipticCurveDoubleAdd

open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F]

-- The affine coordinates of a point, and `none` for the point at infinity.
def coords {W : Affine F} : W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

end Cslib.Crypto.PublicKey.EllipticCurveDoubleAdd
