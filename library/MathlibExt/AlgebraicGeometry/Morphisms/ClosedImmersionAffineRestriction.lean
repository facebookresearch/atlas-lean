/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.TensorComposition
public import MathlibExt.AlgebraicGeometry.Morphisms.ClosedImmersionAffineRestriction.TensorIdentity

/-!
# Restriction of section coefficients along a closed immersion

For a closed immersion `f : X ⟶ Y` and affine opens `V ≤ U` of `Y`, extending the scalars of the
sections of `X` over the preimage of `U` along the restriction from `U` to `V` gives the
sections over the preimage of `V`. The proof uses that the kernel of `f` over `U` generates its
kernel over `V`. On a pure tensor, the comparison is the image of the scalar times the
restricted section.
-/
