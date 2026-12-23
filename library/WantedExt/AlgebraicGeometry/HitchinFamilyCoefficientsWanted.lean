/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies

/-!
# Characteristic sections of a twisted bundle

The remaining request constructs the global elementary characteristic sections of a line-valued
endomorphism of a finite-rank vector bundle, normalized by the characteristic polynomial in each
affine frame.
-/

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies

universe u

/-- Glue the native local characteristic polynomial into the fixed powers. -/
def_wanted characteristicSections (X : Scheme.{u}) (L : X.Modules) (r : ℕ)
    (E : TwistedBundle X L r) : CharacteristicSections E
