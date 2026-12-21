/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleHypersurfacePoleResidue

/-!
# Tests for the simple-pole residue formula
-/

open Combinatorics.SimpleHypersurfacePoleResidue
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.HolomorphicDeRham
open TopologicalSpace
open scoped Manifold ContDiff

-- In one dimension the deleted minor is the empty determinant.
example (w : Fin 0 → CoordinateSpace 1) : delCoeff 1 0 w = 1 :=
  Matrix.det_isEmpty (n := Fin 0)

-- Deleting the middle coordinate in dimension three gives a minus sign and columns 0, 2.
example (X : ComplexScheme) [AnalyticManifold X 3] (U : Opens (space X))
    (z : Fin 3 → space X → ℂ)
    (hz : ∀ j, ContMDiffOn 𝓘(ℂ, CoordinateSpace 3) 𝓘(ℂ, ℂ) ∞ (z j) ↑U)
    (hdz : ∀ (x : U) (j : Fin 3) (v : CoordinateSpace 3), holDiff X 3 (z j) ↑x v = v j)
    (hstar : ∀ (x : U) (j : Fin 3), z j ↑x ≠ 0) (Q A : space X → ℂ)
    (hQ : ContMDiffOn 𝓘(ℂ, CoordinateSpace 3) 𝓘(ℂ, ℂ) ∞ Q ↑U)
    (hA : ContMDiffOn 𝓘(ℂ, CoordinateSpace 3) 𝓘(ℂ, ℂ) ∞ A ↑U)
    (hQk : ∀ x : U, partDeriv X 3 Q 1 ↑x ≠ 0) (θ : holomorphicForms X 3 U 2)
    (hwedge : ∀ (x : U) (v : Fin 3 → CoordinateSpace 3),
      wedgeExpand 3 (holDiff X 3 Q ↑x) (θ.1 x) v = A ↑x * volCoeff 3 v)
    (x : U) (hx : Q ↑x = 0) (w : Fin 2 → CoordinateSpace 3)
    (hw : ∀ i, holDiff X 3 Q ↑x (w i) = 0) :
    θ.1 x w = -(A ↑x / partDeriv X 3 Q 1 ↑x) * (w 0 0 * w 1 2 - w 0 2 * w 1 0) := by
  have minor : delCoeff 3 1 w = w 0 0 * w 1 2 - w 0 2 * w 1 0 :=
    Matrix.det_fin_two (fun i j => w i (delIdx 3 1 j))
  simpa [residueCoeff, minor] using
    simple_hypersurface_pole_residue X 3 U 1 z hz hdz hstar Q A hQ hA hQk θ hwedge x hx w hw
