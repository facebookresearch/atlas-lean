/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.Fogarty

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
open WantedExt.AlgebraicGeometry.SurfaceHilbertSmoothness

universe u

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (.of k))) [IsProper X.hom]
    [SmoothOfRelativeDimension 2 X.hom] [GeometricallyIrreducible X.hom]
    (hproj : IsProjective X)

include hproj

example (n : ℕ) (M : HilbertPointsModel X n) : SmoothOfRelativeDimension (2 * n) M.H.hom :=
  hilbertPoints_smooth k X hproj n M

example (M : HilbertPointsModel X 0) : SmoothOfRelativeDimension 0 M.H.hom := by
  simpa using hilbertPoints_smooth k X hproj 0 M
