/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyCompAssoc

open WeierstrassCurve

/-- Composing with the identity in the middle. -/
example {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    [W₃.IsElliptic] (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp (Isogeny.id W₂)).comp φ = ψ.comp φ := by
  rw [Isogeny.comp_assoc, Isogeny.id_comp]
