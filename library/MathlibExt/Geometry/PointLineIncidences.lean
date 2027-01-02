/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.GallaiTriangleLineArrangement
public import MathlibExt.Geometry.SzemerediTrotter.PlaneIncidenceDrawing

/-!
# Point–line incidences in the real plane
-/

@[expose] public section

namespace MathlibExt.Geometry

open GallaiTriangleLineArrangementErdosProblem209Wanted (IsLine)
open SzemerediTrotter.IncidenceAlgebra (Plane)

open Classical in
/-- For finite sets $P$ of points and $L$ of affine lines in the real plane, $I(P,L)$ is the
set of ordered pairs $(p,\ell) \in P \times L$ with $p \in \ell$. A line is an affine subspace
with one-dimensional direction. The number of incidences is $|I(P,L)|$.

Source: [Zeev Dvir, *Incidence Theorems and Their Applications* (Chapter 2 overview, p. 5;
§2.1, p. 9, definition before Theorem 2.1.1) (not read; unverified)][dvir2012incidence]. -/
noncomputable def pointLineIncidences (P : Finset Plane)
    (L : Finset {ℓ : AffineSubspace ℝ Plane // IsLine ℓ}) :
    Finset (Plane × {ℓ : AffineSubspace ℝ Plane // IsLine ℓ}) :=
  (P ×ˢ L).filter fun x => x.1 ∈ x.2.val

end MathlibExt.Geometry
